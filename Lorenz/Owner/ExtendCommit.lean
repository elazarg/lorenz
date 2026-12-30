import Lorenz.Owner.Commit
import Lorenz.Owner.Prune

/-!
# Return a retained destination and its unchanged source

The caller keeps the original destination prefix and source. The guest
returns just the committed suffix followed by a regular eight-word footer.
Discarding a tentative suffix therefore needs no extra tag.
-/
namespace Lorenz.Owner.Extend
open Scalar Stream.Fold

private def source (xs : List Word) (spare : Nat) : Fact.Tree :=
  .pair (.pair (.atom spare) (.words xs)) (.atom 0)

def read (dst xs : List Word) (spare : Nat) (packet : List Word) : Option Observation := do
  let (.pair dest _,u) ← readFooter (dst ++ packet) | none
  return (.pair dest (source xs spare),u)

private def together (tag : Tag) (dst src : Fact.Tree) : Fact.Tree :=
  .pair (match tag with
    | .plain => dst
    | .left => .inl dst
    | .right => .inr dst) src

private theorem append_ok {v : Env} {n : Quantity} (dst suffix xs : List Word) (saved : Nat)
    (len : n.eval v = (dst ++ suffix).length) (spare : Quantity) (tag : Tag)
    (u : Charges) {p : Script} (ok : record n spare [] tag u = some p) :
    Returns ((p.eval v).map (suffix ++ ·))
      (if (u.eval v).Fits (grant v) then
        some (together tag (.pair (.atom (spare.eval v)) (.words (dst ++ suffix)))
          (source xs saved),u.eval v)
       else none) (read dst xs saved) := by
  have h := receipt_ok len spare tag u ok
  unfold Returns at *
  cases wire : p.eval v <;> rw [wire] at h
  · split at h
    · contradiction
    · rename_i no
      rw [ite_eq_right no]
      rfl
  · split at h
    · rename_i yes
      simp only [yes,ite_true,Option.map_some] at h ⊢
      rw [read,← List.append_assoc,Option.some.inj h]
      rfl
    · contradiction

private def same (x y : Quantity) : Bool :=
  x.safe && y.safe && Stream.Measured.sameArgs [x.emit] [y.emit]

private theorem same_ok {x y : Quantity} (ok : same x y) (v : Env) : x.eval v = y.eval v := by
  simp only [same,Bool.and_eq_true] at ok
  rw [← Quantity.emit_ok ok.1.1 v,← Quantity.emit_ok ok.1.2 v,
    (List.cons.inj (Stream.Measured.sameArgs_eq ok.2)).1]

private def report (d srcSpare : Quantity) (q : Emission) (u : Charges)
    (spare : Quantity) (tag : Tag) : Symbol → Symbol → Option Stream.Block
  | .retained len keep, .pair (.pair (.atom s) (.words [])) (.atom (.lit 0)) =>
    if same len d && same s srcSpare then do
      let p ← record (if keep then d.add q.width else d) spare [] tag u
      if p.fits then return if keep then p.improve.body else rollback p else none
    else none
  | _, _ => none

def commit (d srcSpare : Quantity) (q : Emission) (u : Charges) : Symbol → Option Stream.Block
  | .pair (.pair (.atom s) b) src => report d srcSpare q u s .plain b src
  | .pair (.inl (.pair (.atom s) b)) src => report d srcSpare q u s .left b src
  | .pair (.inr (.pair (.atom s) b)) src => report d srcSpare q u s .right b src
  | _ => none

variable {xs : List Word} {d srcSpare : Quantity} {q : Emission} {μ : Rewrite} {t : Stream.Frame}
    (paid : q.Agrees xs t.env μ) (live : t.stopped = false) (mark : t.sink.mark = 0)
    (sent : t.output.reverse = μ.output t.env)
include paid live mark sent

private theorem report_ok (u : Charges) (spare : Quantity) (tag : Tag) (out src : Symbol)
    {b : Stream.Block} (ok : report d srcSpare q u spare tag out src = some b) :
    Returns (packet (exec [xs] b t))
      (if (u.eval t.env).Fits (grant t.env) then
        some (together tag (.pair (.atom (spare.eval t.env)) (out.eval xs t.env μ))
          (src.eval xs t.env μ),u.eval t.env)
       else none) (read (μ.prefix (d.eval t.env)) xs (srcSpare.eval t.env)) := by
  unfold report at ok
  split at ok <;> try contradiction
  rename_i len keep s
  split at ok <;> try contradiction
  rename_i matched
  obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp matched
  simp only [Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨p,hp,block⟩ := ok
  split at block <;> try contradiction
  cases block
  simp only [Symbol.eval,same_ok hd t.env,same_ok hs t.env,
    show Runs.eval [] t.env = [] from rfl,List.append_nil,Quantity.eval_lit]
  cases keep
  · let w := { t with sink := t.sink.finish 0 }
    have empty : w.output.reverse = [] := by
      simp [w,Stream.Frame.output,Stream.Sink.finish_data,Stream.Sink.committed,mark]
    have discard : exec [xs] (.step (.finish (.lit 0))) t = w := rfl
    simp only [rollback,exec_seq,Stream.Block.exits,Bool.false_and,Bool.false_eq_true,
      ite_false,discard]
    rw [Script.append_packet _ _ _ (show w.stopped = false from live),Script.improve_ok,empty]
    change Returns ((p.eval t.env).map ([] ++ ·)) _ _
    simpa only [List.append_nil,source] using
      append_ok (v := t.env) (n := d) (μ.prefix (d.eval t.env)) [] xs
        (srcSpare.eval t.env) (by simp) spare tag u hp
  · simp only [ite_true]
    rw [Script.append_packet _ _ _ live,Script.improve_ok,sent]
    exact append_ok (v := t.env) (n := d.add q.width) _ _ _ _
      (by rw [Quantity.eval_add,List.length_append,Rewrite.prefix_length,paid.2.2])
      spare tag u hp

theorem commit_ok (u : Charges) (out : Symbol) {b : Stream.Block}
    (ok : commit d srcSpare q u out = some b) :
    Returns (packet (exec [xs] b t))
      (if (u.eval t.env).Fits (grant t.env) then some (out.eval xs t.env μ,u.eval t.env)
       else none) (read (μ.prefix (d.eval t.env)) xs (srcSpare.eval t.env)) := by
  unfold commit at ok
  split at ok
  · exact report_ok paid live mark sent u _ .plain _ _ ok
  · exact report_ok paid live mark sent u _ .left _ _ ok
  · exact report_ok paid live mark sent u _ .right _ _ ok
  · contradiction

end Lorenz.Owner.Extend
