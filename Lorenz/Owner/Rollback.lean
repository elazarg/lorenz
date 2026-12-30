import Lorenz.Owner.Footer

/-!
# Return the staged input without a second scan

A retaining footer carries the same tag and usage with bit 2 of the
tag set. Only a bare footer can retain the prefix. A replacement may
still be empty, so testing the packet length alone would be ambiguous.
-/
namespace Lorenz.Owner
open Scalar Stream.Fold

def readChoice (xs packet : List Word) : Option Observation :=
  readFooter packet <|>
    match packet with
    | [tag,cap,s,sr,c,cr,f,fr] => decode xs [tag-4,cap,s,sr,c,cr,f,fr]
    | _ => none

theorem Returns.replaced {wire : Option (List Word)} {expected : Option Observation}
    (h : Returns wire expected) (xs : List Word) : Returns wire expected (readChoice xs) := by
  unfold Returns at *
  cases wire with
  | none => exact h
  | some packet =>
    cases expected with
    | none => contradiction
    | some r =>
      have ok := Option.some.inj h
      simp [readChoice,ok]

private theorem retain_eq (xs : List Word) (tag : Tag) (cap s sr c cr f fr : Word) :
    readChoice xs [tag.code+4,cap,s,sr,c,cr,f,fr] = decode xs [tag.code,cap,s,sr,c,cr,f,fr] := by
  cases tag <;> rfl

/-- The discard reinstates the checkpoint. The host still owns the
original, so the only words published here are the tagged receipt. -/
def rollback (p : Script) : Stream.Block :=
  .seq (.step (.finish (.lit 0))) p.improve.body

theorem rollback_ok (xs : List Word) (t : Stream.Frame) (live : t.stopped = false)
    (mark : t.sink.mark = 0) {n : Quantity} (len : n.eval t.env = xs.length)
    (spare : Quantity) (tag : Tag) (u : Charges) {p : Script}
    (ok : record n spare [] tag u true = some p) :
    Returns (packet (exec [xs] (rollback p) t))
      (if (u.eval t.env).Fits (grant t.env) then
        some (tag.pack (.pair (.atom (spare.eval t.env)) (.words xs)),u.eval t.env)
       else none) (readChoice xs) := by
  let w := { t with sink := t.sink.finish 0 }
  have empty : w.output.reverse = [] := by
    simp [w,Stream.Frame.output,Stream.Sink.finish_data,Stream.Sink.committed,mark]
  have discard : exec [xs] (.step (.finish (.lit 0))) t = w := rfl
  simp only [rollback,exec_seq,Stream.Block.exits,Bool.false_and,Bool.false_eq_true,ite_false,discard]
  rw [Script.append_packet _ _ _ (show w.stopped = false from live),Script.improve_ok,empty]
  change Returns ((p.eval t.env).map ([] ++ ·)) _ _
  unfold record at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    let cap := (Runs.size n []).add spare
    have plain : record n spare [] tag u = some (authorize u (receipt tag cap u [])) := by
      simp only [record,h,ite_true,cap]
    have eq := record_ok len spare [] tag u plain
    rw [show Runs.eval [] t.env = [] from rfl,List.append_nil] at eq
    have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    unfold Reports at eq
    unfold Returns
    rw [authorize_ok safe] at eq ⊢
    split
    · rename_i yes
      rw [ite_eq_left yes,ite_eq_left yes] at eq
      simpa only [receipt,Script.eval,List.map_cons,List.map_nil,Runs.emit,
        List.flatMap_nil,List.append_nil,List.nil_append,Option.map_some,Expr.eval,Expr.run,
        ite_true,Bool.false_eq_true,ite_false,retain_eq,cap] using eq
    · rfl
  · contradiction

end Lorenz.Owner
