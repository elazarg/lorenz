import Lorenz.Owner.OutputPass
import Lorenz.Owner.Footer

/-! A full-buffer return uses the same gates and tagged layout as an
append. Check that the selected scan supplies exactly the returned data. -/
namespace Lorenz.Owner.OutputPass
open Scalar Stream.Fold

private def report (a : OutputPass) (n s : Quantity) (b : Symbol) (tag : Tag) (u : Charges) :=
  if a.accepts b then record (a.width n) s [] tag u else none

def terminal (a : OutputPass) (n : Quantity) (u : Charges) : Symbol → Option Script
  | .pair (.pair (.atom s) b) (.atom (.lit 0)) => a.report n s b .plain u
  | .pair (.inl (.pair (.atom s) b)) (.atom (.lit 0)) => a.report n s b .left u
  | .pair (.inr (.pair (.atom s) b)) (.atom (.lit 0)) => a.report n s b .right u
  | _ => none

variable {xs : List Word} {n : Quantity} {t : Stream.Frame} {μ : Rewrite} {a : OutputPass}
    (live : t.stopped = false) (len : n.eval t.env = xs.length)
    (sent : t.output.reverse = a.data xs μ)
include live len sent

private theorem report_ok (s : Quantity) (b : Symbol) (tag : Tag) (u : Charges)
    {p : Script} (ok : a.report n s b tag u = some p) :
    Returns (packet (exec [xs] p.improve.body t))
      (if (u.eval t.env).Fits (grant t.env) then
        some (tag.pack (.pair (.atom (s.eval t.env)) (b.eval xs t.env μ)),u.eval t.env)
       else none) := by
  unfold report at ok
  split at ok
  · rename_i matched
    rw [a.accepts_ok xs t.env μ b matched]
    exact footer_ok t live sent (a.width_ok len μ) s tag u ok
  · contradiction

theorem terminal_ok (u : Charges) (out : Symbol) {p : Script}
    (ok : a.terminal n u out = some p) :
    Returns (packet (exec [xs] p.improve.body t))
      (if (u.eval t.env).Fits (grant t.env) then
        some (out.eval xs t.env μ,u.eval t.env)
       else none) := by
  unfold terminal at ok
  split at ok
  · exact report_ok live len sent _ _ .plain u ok
  · exact report_ok live len sent _ _ .left u ok
  · exact report_ok live len sent _ _ .right u ok
  · contradiction

end Lorenz.Owner.OutputPass
