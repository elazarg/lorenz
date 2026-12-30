import Lorenz.Plugin.Code
import Lorenz.Wasm.Analyze

/-!
# Fusing the two counters of a bounded repeat

The lowered loop tries up to the static limit. Each visit breaks on
zero or decrements a saved word before executing the body. A descending
traversal does exactly that many successful visits with one private
cursor. Its visible binding must still hold the decremented word.

The rewrite keeps the initial assignment, including any trap. It requires
an unsigned upper bound on the saved word and checks that the body cannot
change it between visits. Reading the word is harmless.
-/
namespace Lorenz.Plugin
open Wasm (Word Env Expr Domain)

namespace Countdown

/-- Range inference may fail, for instance on a possible trap. Every
successful result still fits in a word. -/
private def high (ρ : Domain) (e : Expr) : Nat :=
  ((e.analyze ρ).map (·.range.hi)).getD (2^32 - 1)

private theorem high_ok {e : Expr} {w : Env} {v : Word} {ρ : Domain} (given : ρ.Models w)
    (ok : e.eval w = some v) : v.toNat ≤ high ρ e := by
  unfold high
  cases h : e.analyze ρ with
  | none => exact Nat.le_sub_one_of_lt v.isLt
  | some q =>
    obtain ⟨_,val,range,_⟩ := Expr.analyze_sound h given
    cases val.symm.trans ok
    exact range.2

/-- Scalar minimum lowers to a select. Its comparison ties the chosen
word to both operands, a fact lost by joining their ranges. -/
def upper (ρ : Domain) : Expr → Nat
  | .select x y test =>
    if test = .bin .le x y then min (upper ρ x) (upper ρ y) else high ρ (.select x y test)
  | e => high ρ e

theorem upper_ok {e : Expr} {w : Env} {v : Word} {ρ : Domain} (given : ρ.Models w)
    (ok : e.eval w = some v) : v.toNat ≤ upper ρ e := by
  induction e generalizing v with
  | select x y test ix iy _ =>
    rw [upper]
    split
    · rename_i eq
      subst test
      cases hx : x.eval w with
      | none => simp [Expr.eval, hx] at ok
      | some a =>
        cases hy : y.eval w with
        | none => simp [Expr.eval, hx, hy] at ok
        | some b =>
          have left := ix hx
          have right := iy hy
          by_cases le : a ≤ b <;>
            simp [Expr.eval, hx, hy, Wasm.Bin.apply, Wasm.truth, le] at ok <;>
            subst v <;> simp only [BitVec.le_def] at le <;> omega
    · exact high_ok given ok
  | _ => exact high_ok given ok

/-- Only the selected item of a merge is bound in the body. The two
temporary heads used by its comparator do not write ordinary locals. -/
def unbound (i : Nat) : Traversal → Bool
  | .each _ j | .merge _ _ _ _ _ j | .down _ j => i != j
  | .zip _ _ j k => i != j && i != k
  | .times _ => true

theorem unbound_ok {t : Traversal} {i n : Nat} {s u : State} {rest next : Tails}
    (ok : unbound i t = true) (run : t.advance rest s n = some (next,u)) :
    u.env i = s.env i := by
  cases t <;> simp only [unbound, Bool.and_eq_true, bne_iff_ne] at ok
  case each | down => cases run; simp [Wasm.store, ok]
  case zip => cases run; simp [Wasm.store, ok.1, ok.2]
  case times => cases run; rfl
  case merge =>
    simp only [Traversal.advance] at run
    split at run
    · cases run; simp [Wasm.store, ok]
    split at run
    · cases run; simp [Wasm.store, ok]
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp run
    split at h <;> cases h <;> simp [Wasm.store, ok]

def keeps (i : Nat) : Code → Bool
  | .skip | .stop | .emit _ | .finish _ => true
  | .set j _ => i != j
  | .update _ old _ hit => i != old && i != hit
  | .seq a b | .branch _ a b => keeps i a && keeps i b
  | .probe _ j _ a b => i != j && keeps i a && keeps i b
  | .loop t b => unbound i t && keeps i b

theorem keeps_ok {i : Nat} {b : Code} {rs : Stream.Readers} {s t : State}
    (ok : keeps i b = true) (run : b.eval rs s = some t) : t.env i = s.env i := by
  induction b generalizing s t with
  | skip | stop => cases run; rfl
  | set j e =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp run
    simp [Wasm.store, bne_iff_ne.mp ok]
  | emit _ | finish _ =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp run
    rfl
  | update index old value hit =>
    simp only [keeps, Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp run
    split at result
    · cases result
      simp [Wasm.store, ok.2]
    · cases value with
      | none => cases result; simp [Wasm.store, ok.1, ok.2]
      | some _ =>
        obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp result
        cases finish
        simp [Wasm.store, ok.1, ok.2]
  | seq a b ha hb =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,h,tail⟩ := Option.bind_eq_some_iff.mp run
    have same := ha left h
    split at tail
    · cases tail; exact same
    exact (hb right tail).trans same
  | branch e a b ha hb =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,_,arm⟩ := Option.bind_eq_some_iff.mp run
    split at arm
    · exact hb right arm
    · exact ha left arm
  | probe r j e a b ha hb =>
    simp only [keeps, Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨_,_,arm⟩ := Option.bind_eq_some_iff.mp run
    split at arm
    · rw [ha ok.1.2 arm]
      simp [Wasm.store,ok.1.1]
    · exact hb ok.2 arm
  | loop tr b hb =>
    obtain ⟨free,body⟩ := Bool.and_eq_true_iff.mp ok
    have go (n : Nat) (rest : Tails) (s : State)
        (done : visits tr (b.eval rs) n rest s = some t) : t.env i = s.env i := by
      induction n generalizing rest s with
      | zero => cases done; rfl
      | succ n ih =>
        obtain ⟨⟨tail,u⟩,step,more⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨v,pass,last⟩ := Option.bind_eq_some_iff.mp more
        have same := (hb body pass).trans (unbound_ok free step)
        split at last
        · cases last; exact same
        exact (ih _ _ last).trans same
    exact go _ _ _ run

private def decrement (i : Nat) : Code :=
  .branch (.get i) (.set i (.bin .sub (.get i) (.const 1))) .stop

/-- The source may have extra attempts left when the saved word is
zero. Its next attempt immediately exits and clears the stop flag.
Positive visits write the same remaining count before running the body. -/
private theorem visits_eq (rs : Stream.Readers) (i cap : Nat) (b : Code)
    (safe : keeps i b = true) (attempts remaining : Nat) (s : State)
    (running : s.stopped = false) (value : (s.env i).toNat = remaining)
    (fit : remaining ≤ attempts) :
    visits (.down cap i) (b.eval rs) remaining ([],[]) s =
      visits (.times cap) ((Code.seq (decrement i) b).eval rs) attempts ([],[]) s := by
  induction attempts generalizing remaining s with
  | zero => rw [Nat.eq_zero_of_le_zero fit]; rfl
  | succ n ih =>
    cases remaining with
    | zero =>
      have zero : s.env i = 0 := BitVec.eq_of_toNat_eq value
      have reset : {s with stopped := false} = s := by rw [← running]
      simp [visits, Traversal.advance, decrement, Code.eval, Expr.eval, zero, reset]
    | succ k =>
      have small : k < 2^32 := by omega
      have nonzero : s.env i ≠ 0 := by simp [BitVec.toNat_eq, value]
      have sub : s.env i - 1 = BitVec.ofNat 32 k := by
        have one : (1 : Word) ≤ s.env i := by
          rw [BitVec.le_def, show (1 : Word).toNat = 1 by rfl, value]
          omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le one, value, show (1 : Word).toNat = 1 by rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
        rfl
      let u := s.write i (BitVec.ofNat 32 k)
      have ready : (Code.seq (decrement i) b).eval rs s = b.eval rs u := by
        simp only [decrement, Code.eval, Expr.eval, Wasm.Bin.apply, bind, Option.bind_some,
          ite_eq_right nonzero, sub, Option.map_some, u, State.write, running, Bool.false_eq_true,
          ite_false]
      rw [visits, visits]
      simp only [Traversal.advance, bind, Option.bind_some, ready]
      cases run : b.eval rs u with
      | none => rfl
      | some t =>
        simp only [Option.bind_some]
        split
        · rfl
        · rename_i active
          have same : (t.env i).toNat = k := by
            rw [keeps_ok safe run]
            simp [u, Wasm.store, Nat.mod_eq_of_lt small]
          exact ih k t (Bool.eq_false_iff.mpr active) same (Nat.le_of_succ_le_succ fit)

private def pair (a b : Code) : Code :=
  match a, b with
  | .set i e, .loop (.times cap) (.seq test body) =>
    if test = decrement i ∧ upper .full e ≤ cap ∧ keeps i body then
      .seq a (.loop (.down cap i) body)
    else .seq a b
  | _, _ => .seq a b

private theorem pair_ok (a b : Code) (rs : Stream.Readers) (s : State) :
    (pair a b).eval rs s = (Code.seq a b).eval rs s := by
  unfold pair
  split
  · rename_i i e cap test body
    split
    · rename_i ok
      obtain ⟨rfl,bounded,safe⟩ := ok
      simp only [Code.eval]
      cases val : e.eval s.env with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        split
        · rfl
        · rename_i active
          have fit := Nat.le_trans (upper_ok (Domain.full_models s.env) val) bounded
          have same : ((s.write i v).env i).toNat = v.toNat := by simp [Wasm.store]
          have fuel : (Traversal.down cap i).fuel rs (s.write i v) = v.toNat := by
            simp only [Traversal.fuel, Traversal.clamp, Traversal.visits, Traversal.count,
              same, Nat.min_eq_right fit]
          rw [fuel]
          exact visits_eq rs i cap body safe cap v.toNat _ (Bool.eq_false_iff.mpr active) same fit
    · rfl
  · rfl

end Countdown

/-- Fold bounded repeats from the inside out before any simplification
of the test and decrement introduced by lowering. -/
def Code.countdown : Code → Code
  | .seq a b => Countdown.pair a.countdown b.countdown
  | .branch t y n => .branch t y.countdown n.countdown
  | .probe r i e y n => .probe r i e y.countdown n.countdown
  | .loop t b => .loop t b.countdown
  | p => p

theorem Code.countdown_correct (p : Code) (rs : Stream.Readers) (s : State) :
    p.countdown.eval rs s = p.eval rs s := by
  induction p generalizing s with
  | loop t b ih => rw [countdown, eval, eval, funext ih]
  | _ => simp_all only [countdown, Countdown.pair_ok, eval]

end Lorenz.Plugin
