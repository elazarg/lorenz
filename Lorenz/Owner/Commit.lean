import Lorenz.Owner.Speculate
import Lorenz.Owner.Rollback
import Lorenz.Owner.Limits

/-!
# Select the published buffer

A returning procedure may keep the tentative stream output or return
the original buffer. A tagged footer tells the host which data to use. The logical gate may still deny publication.
-/
namespace Lorenz.Owner.Emission
open Scalar Stream.Fold

private def report (q : Emission) (n spare : Quantity) (tag : Tag) (u : Charges) :
    Symbol → Option Stream.Block
  | .emitted => do
    let p ← record q.width spare [] tag u
    if p.fits then return p.improve.body else none
  | .words [] => do
    let p ← record n spare [] tag u true
    if p.fits then return rollback p else none
  | _ => none

def commit (q : Emission) (n : Quantity) (u : Charges) : Symbol → Option Stream.Block
  | .pair (.pair (.atom s) b) (.atom (.lit 0)) => q.report n s .plain u b
  | .pair (.inl (.pair (.atom s) b)) (.atom (.lit 0)) => q.report n s .left u b
  | .pair (.inr (.pair (.atom s) b)) (.atom (.lit 0)) => q.report n s .right u b
  | _ => none

variable {xs : List Word} {n : Quantity} {q : Emission} {μ : Rewrite} {t : Stream.Frame}
    (paid : q.Agrees xs t.env μ) (live : t.stopped = false) (mark : t.sink.mark = 0)
    (len : n.eval t.env = xs.length) (sent : t.output.reverse = μ.output t.env)
include paid live mark len sent

private theorem report_ok (spare : Quantity) (tag : Tag) (u : Charges) (out : Symbol)
    {b : Stream.Block} (ok : q.report n spare tag u out = some b) :
    Returns (packet (exec [xs] b t))
      (if (u.eval t.env).Fits (grant t.env) then
        some (tag.pack (.pair (.atom (spare.eval t.env)) (out.eval xs t.env μ)),u.eval t.env)
       else none) (readChoice xs) := by
  unfold report at ok
  split at ok
  · simp only [Bind.bind,Option.bind_eq_some_iff,pure] at ok
    obtain ⟨p,hp,h⟩ := ok
    split at h
    · cases h
      exact (footer_ok (xs := xs) t live sent paid.2.2 spare tag u hp).replaced xs
    · contradiction
  · simp only [Bind.bind,Option.bind_eq_some_iff,pure] at ok
    obtain ⟨p,hp,h⟩ := ok
    split at h
    · cases h
      simp only [Symbol.eval,show Runs.eval [] t.env = [] from rfl,List.append_nil]
      exact rollback_ok xs t live mark len spare tag u hp
    · contradiction
  · contradiction

theorem commit_ok (u : Charges) (out : Symbol) {b : Stream.Block}
    (ok : q.commit n u out = some b) :
    Returns (packet (exec [xs] b t))
      (if (u.eval t.env).Fits (grant t.env) then some (out.eval xs t.env μ,u.eval t.env)
       else none) (readChoice xs) := by
  unfold commit at ok
  split at ok
  · exact report_ok paid live mark len sent _ .plain u _ ok
  · exact report_ok paid live mark len sent _ .left u _ ok
  · exact report_ok paid live mark len sent _ .right u _ ok
  · contradiction

end Lorenz.Owner.Emission
