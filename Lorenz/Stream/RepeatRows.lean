import Lorenz.Stream.ExitWidth
import Lorenz.Stream.Repeat
import Lorenz.Stream.LengthWords

/-! A quotient of an immutable reader length can supply the schedule for
a counted loop. A minimum still samples its own counter once at entry. -/
namespace Lorenz.Stream
open Scalar

private structure Quotient (names : List String) (e : Expr) where
  i : Nat
  d : Nat
  value : ∀ {f : Frame} {rs}, f.Sized names rs →
    (e.eval f.env).toNat = (readAt rs i).length / d

/-- Keep a tighter static ceiling, including a guaranteed first-visit exit.
Bare length counts retain the existing scan and its public quote. -/
private def quotient (names : List String) (fuel : Nat) : (e : Expr) → Option (Quotient names e)
  | .bin .div (.var key) (.lit d) =>
    if 0 < d.toNat ∧ largest / d.toNat ≤ fuel then
      match found : (names.map fun x => "len(" ++ x ++ ")").idxOf? key with
      | some i => some ⟨i, d.toNat, by
          intro f rs sized
          obtain ⟨hi,eq,_⟩ := List.idxOf?_eq_some_iff.mp found
          have valid : i < names.length := by simpa using hi
          have name : Rows.lengthKey names i = key := by
            simpa [Rows.lengthKey, List.getElem?_eq_getElem valid] using eq
          change (f.env key).toNat / d.toNat = _
          rw [← name, sized i valid]⟩
      | none => none
    else none
  | _ => none

private inductive Schedule (names : List String) (e : Expr) where
  | whole (q : Quotient names e)
  | capped (i d : Nat) (fit : ∀ {f : Frame} {rs}, f.Sized names rs →
      (e.eval f.env).toNat ≤ (readAt rs i).length / d)

private def schedule (names : List String) (fuel : Nat) : (e : Expr) → Option (Schedule names e)
  | .bin .min x y =>
    match quotient names fuel x, quotient names fuel y with
    | some q, _ => some (.capped q.i q.d (by
        intro f rs sized
        rw [← q.value sized]
        exact Nat.le_trans (Bin.min.bound _ _ (Nat.le_refl _) (Nat.le_refl _))
          (Nat.min_le_left ..)))
    | _, some q => some (.capped q.i q.d (by
        intro f rs sized
        rw [← q.value sized]
        exact Nat.le_trans (Bin.min.bound _ _ (Nat.le_refl _) (Nat.le_refl _))
          (Nat.min_le_right ..)))
    | _, _ => none
  | e => (quotient names fuel e).map .whole

private def fuel : Block → Nat
  | .seq _ (.scan (.times n) _) => n
  | _ => 0

def Block.countedOn (names : List String) (key : String) (e : Expr) (body : Block) : Block :=
  let original := counted key e body
  match schedule names (fuel original) e with
  | some (.whole q) => .scan (.rows q.i q.d) body
  | some (.capped i d _) =>
    .seq (.step (.assign key e)) (.scan (.rows i d) (.seq (.step (.countDown key)) body))
  | none => original

namespace Fold

private theorem exec_rows (rs : Readers) (i d : Nat) (b : Block) (f : Frame) :
    exec rs (.scan (.rows i d) b) f =
      exec rs (.scan (.times ((readAt rs i).length / d)) b) f :=
  congrArg Prod.fst (rows_eq_times rs i d b f 0)

/-- A live loop visits the requested number of times unless its own body
breaks. The enclosing cursors and stop flag survive either way. -/
theorem countedOn {α : Type} {rs : Readers} {b : Block}
    {inv : Env → Sink → α → Prop} {step : α → α × Bool}
    (h : Repeats rs b inv step) (e : Expr) (key : String)
    (hide : ∀ (s : Frame) x v, inv s.env s.sink v → inv (s.write key x).env s.sink v)
    (keep : ∀ s, s.stopped = false → (exec rs b s).env key = s.env key)
    (f : Frame) {names} (sized : f.Sized names rs)
    {a : α} (live : f.stopped = false) (init : inv f.env f.sink a) :
    let out := exec rs (.countedOn names key e b) f
    inv out.env out.sink (repeatUntil step (e.eval f.env).toNat a) ∧
      out.cursors = f.cursors ∧ out.stopped = false := by
  unfold Block.countedOn
  dsimp only
  split
  · rename_i q _
    rw [exec_rows, q.value sized]
    exact times h _ f live init
  · rename_i i d fit _
    have result := countdown h e key hide keep f live init (fit sized)
    simp only [exec_seq, exec_rows] at result ⊢
    exact result
  · have eq : exec rs (.counted key e b) f = exec rs (.repeatWord key e b) f :=
      congrArg Prod.fst (Block.counted_eq key e b rs f 0)
    rw [eq]
    exact repeated h e key hide keep f live init

end Fold
end Lorenz.Stream
