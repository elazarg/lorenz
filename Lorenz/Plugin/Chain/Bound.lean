import Lorenz.Plugin.Chain.Meter

/-!
# A ceiling for every exit from a two-pass plugin

Supply any sound body bounds. The wrapper adds its argument loads,
calls and the admission and publication paths. A denial can take an
extra return at the final gate, but it never pays for a helper call.
-/
namespace Lorenz.Plugin.Chain.Image
open Wasm (Cost Env Word)
open Memory (inputTest priceTest wordTest ret gateMeter terminal)

/-- The successful gate path has no early return. -/
private def checks (p : Plan) : Cost :=
  let time := appendCost (inputTest p) (priceTest p.steps.cost)
  appendCost (appendCost time (priceTest p.cells.cost)) wordTest

/-- The largest terminal path reaches the host call. Both replies
have the same cost. -/
def bound (m : Image) (a b : Cost) : Cost :=
  m.finishFee (checks m.gate) a b 1 1

private theorem append_mono {a b A B : Cost} (ha : a.Le A) (hb : b.Le B) :
    (appendCost a b).Le (appendCost A B) := by
  simp only [Cost.Le, appendCost] at *
  omega

private theorem before (a b : Cost) : a.Le (appendCost a b) := by
  simp only [Cost.Le, appendCost]
  omega

private theorem price_mono {a b : Cost} (h : a.Le b) : (priceTest a).Le (priceTest b) := by
  simp only [Cost.Le, priceTest] at *
  omega

private theorem terminal_le (flag calls : Word) : (terminal flag calls).Le (terminal 1 1) := by
  change (terminal flag calls).Le ⟨12,2,1⟩
  unfold terminal Cost.Le
  split <;> (try split) <;> decide

private theorem ret_le : ret.Le (terminal 1 1) := by unfold Cost.Le; decide

private theorem gate_path (p : Plan) (w : Env) :
    let path := gateMeter p w
    path.2.Le (if path.1 = some true then checks p else appendCost (checks p) ret) := by
  let v := p.gateEnv w
  have time := append_mono (.refl (inputTest p)) (price_mono (p.steps.spent_le v))
  have room := append_mono time (price_mono (p.cells.spent_le v))
  have depth := append_mono room (.refl wordTest)
  have space := (before ..).trans depth
  have work := (before ..).trans space
  have start := (before ..).trans work
  unfold gateMeter
  dsimp only
  split
  · exact append_mono start (.refl ret)
  split
  · exact work.trans (before ..)
  split
  · exact append_mono work (.refl ret)
  split
  · exact space.trans (before ..)
  split
  · exact append_mono space (.refl ret)
  split
  · exact append_mono depth (.refl ret)
  · exact depth

variable (m : Image)

private theorem passed (w : Env) {g : Cost} (hg : gateMeter m.gate w = (some true,g)) :
    g.Le (checks m.gate) := by
  have h := gate_path m.gate w
  dsimp only at h
  rw [hg] at h
  exact h

private theorem first_mono {g a G A : Cost} (hg : g.Le G) (ha : a.Le A) :
    (m.firstFee g a).Le (m.firstFee G A) :=
  append_mono (append_mono (append_mono hg (.refl _)) ha) (.refl _)

private theorem last_mono {g a b G A B : Cost} (hg : g.Le G) (ha : a.Le A) (hb : b.Le B) :
    (m.lastFee g a b).Le (m.lastFee G A B) :=
  append_mono (append_mono (m.first_mono hg ha) (.refl _)) hb

private theorem first_last (g a b : Cost) : (m.firstFee g a).Le (m.lastFee g a b) :=
  (before ..).trans (before ..)

theorem bound_mono {a b A B : Cost} (ha : a.Le A) (hb : b.Le B) :
    (m.bound a b).Le (m.bound A B) :=
  append_mono (m.last_mono (.refl _) ha hb) (.refl _)

/-- This also bounds the gate prefix of a rejected or trapping request. -/
theorem gate_le (w : Env) (A B : Cost) : (gateMeter m.gate w).2.Le (m.bound A B) := by
  have start : (checks m.gate).Le (m.firstFee (checks m.gate) A) :=
    (before ..).trans ((before ..).trans (before ..))
  have all := start.trans (m.first_last _ _ B)
  apply (gate_path m.gate w).trans
  split
  · exact all.trans (before ..)
  · exact append_mono all ret_le

theorem firstFee_le (w : Env) {g a A B : Cost} (hg : gateMeter m.gate w = (some true,g))
    (ha : a.Le A) : (m.firstFee g a).Le (m.bound A B) :=
  (m.first_mono (m.passed w hg) ha).trans ((m.first_last _ _ B).trans (before ..))

theorem invalidFee_le (w : Env) {g a A B : Cost} (hg : gateMeter m.gate w = (some true,g))
    (ha : a.Le A) : (m.invalidFee g a).Le (m.bound A B) :=
  append_mono ((m.first_mono (m.passed w hg) ha).trans (m.first_last _ _ B)) ret_le

theorem lastFee_le (w : Env) {g a b A B : Cost} (hg : gateMeter m.gate w = (some true,g))
    (ha : a.Le A) (hb : b.Le B) : (m.lastFee g a b).Le (m.bound A B) :=
  (m.last_mono (m.passed w hg) ha hb).trans (before ..)

theorem finishFee_le (w : Env) {g a b A B : Cost} (hg : gateMeter m.gate w = (some true,g))
    (ha : a.Le A) (hb : b.Le B) (flag calls : Word) :
    (m.finishFee g a b flag calls).Le (m.bound A B) :=
  append_mono (m.last_mono (m.passed w hg) ha hb) (terminal_le flag calls)

end Lorenz.Plugin.Chain.Image
