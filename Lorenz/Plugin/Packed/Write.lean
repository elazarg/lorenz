import Lorenz.Plugin.Machine
import Lorenz.Wasm.ValueBound

/-!
# Checking the values written by a byte pass

A reader load supplies a byte for the duration of its body. An enclosing
binding remains usable across branches, early exits and nested traversals.
The output counters and private cursors are outside these bindings.
-/
namespace Lorenz.Plugin.Packed.Write
open Memory
open Wasm (Word Expr)

def Bytes (mem : Words) : Prop := ∀ i, (mem i).toNat < 256

def Known (slots : Nat) (known : List Nat) (m : Machine) : Prop :=
  ∀ i ∈ known, i < slots ∧ (m.env i).toNat < 256

private def intervals (known : List Nat) : Wasm.Domain :=
  fun i => if i ∈ known then .upper 255 else .any

private def small (known : List Nat) : Expr → Bool :=
  Expr.fitsValue (intervals known) 255

private def bindings : Traversal → List Nat
  | .each _ i | .merge _ _ _ _ _ i => [i]
  | .zip _ _ i j => [j,i]
  | _ => []

private def allowed (slots : Nat) (known : List Nat) : Traversal → Bool
  | .each _ i | .merge _ _ _ _ _ i => decide (i < slots)
  | .zip _ _ i j => decide (i < slots ∧ j < slots)
  | .times _ => true
  | .down _ i => decide (i ∉ known)

/-- A load establishes a fact about its binding only in the hit arm or
visit body. Assigning to a known local must preserve its range. -/
def check (slots : Nat) (known : List Nat) : Code → Bool
  | .skip | .stop | .finish _ => true
  | .set i e => decide (i ∉ known) || small known e
  | .emit e => small known e
  | .update _ i e _ => decide (i < slots) && e.all (small (i::known))
  | .seq x y | .branch _ x y => check slots known x && check slots known y
  | .probe _ i _ y n =>
    decide (i < slots) && check slots (i::known) y && check slots known n
  | .loop t b => allowed slots known t && check slots (bindings t ++ known) b

private def clip (e : Expr) : Expr := .bin .band e (.const 255)

/-- Model storing the low byte and reading it back unsigned. The control
flow, address calculation, and access watches stay on the original machine. -/
def narrow : Code → Code
  | .emit e => .emit (clip e)
  | .update j i e hit => .update j i (e.map clip) hit
  | .seq x y => .seq (narrow x) (narrow y)
  | .branch e x y => .branch e (narrow x) (narrow y)
  | .probe r i e y n => .probe r i e (narrow y) (narrow n)
  | .loop t b => .loop t (narrow b)
  | b => b

variable {slots cur i : Nat} {known : List Nat} {m out : Machine} {v : Word} {p : Plan} {a : Access}

private theorem small_ok {e : Expr} (h : Known slots known m)
    (ok : small known e) (value : e.eval m.env = some v) : v.toNat < 256 := by
  have given : (intervals known).Models m.env := by
    intro i
    unfold intervals
    split
    · next mem => exact Wasm.Range.upper_ok (Nat.le_of_lt_succ (h i mem).2)
    · exact Wasm.Range.any_ok _
  exact Nat.lt_succ_of_le (Expr.fitsValue_ok given ok value)

private theorem mask_eq (ok : v.toNat < 256) : v &&& 255 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod v.toNat 8).trans (Nat.mod_eq_of_lt ok)

private theorem clip_eval {e : Expr} {env : Wasm.Env} (value : e.eval env = some v)
    (byte : v.toNat < 256) : (clip e).eval env = some v := by
  simp only [clip,Expr.eval,value,bind,Option.bind_some,Wasm.Bin.apply,mask_eq byte]

private def Safe (slots : Nat) (known : List Nat) (m : Machine) := Bytes m.mem ∧ Known slots known m

namespace Safe

private theorem set (h : Safe slots known m) (ok : i ∉ known ∨ v.toNat < 256) :
    Safe slots known (m.set i v) := by
  refine ⟨h.1,fun j mem => ⟨(h.2 j mem).1,?_⟩⟩
  by_cases eq : j = i
  · subst j
    simpa [Machine.set,Wasm.store] using ok.resolve_left (fun absent => absent mem)
  · simpa [Machine.set,Wasm.store,eq] using (h.2 j mem).2

private theorem temp (h : Safe slots known m) (fresh : slots ≤ i) :
    Safe slots known (m.set i v) :=
  h.set (.inl fun mem => Nat.not_lt_of_ge fresh (h.2 i mem).1)

private theorem bindByte (h : Safe slots known m) (slot : i < slots) (byte : v.toNat < 256) :
    Safe slots (i::known) (m.set i v) := by
  refine ⟨h.1,?_⟩
  intro j mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact ⟨slot,by simpa [Machine.set,Wasm.store] using byte⟩
  · exact (h.set (.inr byte)).2 j old

private theorem forget {xs : List Nat} (h : Safe slots (xs ++ known) m) :
    Safe slots known m := ⟨h.1, fun j mem => h.2 j (List.mem_append_right _ mem)⟩

private theorem load {r : Nat} (h : Safe slots known m)
    (read : m.load p a r cur = some v) : v.toNat < 256 := by
  unfold Machine.load at read
  obtain ⟨j,_,ok⟩ := Option.bind_eq_some_iff.mp read
  split at ok <;> cases ok
  exact h.1 j

private theorem store (h : Safe slots known m) (byte : v.toNat < 256) (j : Nat) :
    Safe slots known { m with mem := Wasm.store m.mem j v } := by
  refine ⟨fun k => ?_,h.2⟩
  simp only [Wasm.store]
  split
  · exact byte
  · exact h.1 k

private theorem emit (h : Safe p.slots known m) (byte : v.toNat < 256)
    (write : m.emit p a v = some out) : Safe p.slots known out := by
  unfold Machine.emit at write
  obtain ⟨j,_,ok⟩ := Option.bind_eq_some_iff.mp write
  split at ok <;> cases ok
  exact (h.store byte j).temp (Nat.le_refl p.slots)

private theorem put (h : Safe slots known m) (byte : v.toNat < 256)
    (write : m.put p a cur v = some out) : Safe slots known out := by
  unfold Machine.put at write
  obtain ⟨j,_,ok⟩ := Option.bind_eq_some_iff.mp write
  split at ok <;> cases ok
  exact h.store byte j

private theorem start (h : Safe slots known m) (fresh : slots ≤ cur) (t : Traversal) :
    Safe slots known (m.startLoop t cur) := by
  cases t <;> simp only [Machine.startLoop] <;>
    first | exact h.temp fresh | exact (h.temp fresh).temp (by omega)

private theorem next (h : Safe slots known m) (fresh : slots ≤ cur) (t : Traversal) :
    Safe slots known (m.next t cur) := by
  cases t <;> first | exact h | exact h.temp fresh

private theorem advance {t : Traversal} {fee : Wasm.Cost}
    (h : Safe slots known m) (fresh : slots ≤ cur) (ok : allowed slots known t)
    (step : m.advance p a t cur = some (out,fee)) : Safe slots (bindings t ++ known) out := by
  cases t with
  | times => cases step; exact h
  | down =>
    cases step
    exact (h.temp fresh).set (.inl (of_decide_eq_true ok))
  | each =>
    obtain ⟨w,read,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact h.bindByte (of_decide_eq_true ok) (h.load read)
  | zip r s x y =>
    have slotsOK : x < slots ∧ y < slots := of_decide_eq_true ok
    simp only [Machine.advance,bind,Option.bind_eq_some_iff] at step
    obtain ⟨w,first,z,second,eq⟩ := step
    cases eq
    have left := h.bindByte slotsOK.1 (h.load first)
    exact left.bindByte slotsOK.2 (left.load second)
  | merge r s x y e i =>
    have item : i < slots := of_decide_eq_true ok
    have right : slots ≤ cur+1 := Nat.le.step fresh
    rw [Machine.advance] at step
    split at step
    · obtain ⟨u,read,rest⟩ := Option.bind_eq_some_iff.mp step
      dsimp only at rest
      have left := h.temp (v := u) (i := cur+2) (by omega)
      have byte := h.load read
      split at rest
      · simp only [bind,Option.bind_eq_some_iff] at rest
        obtain ⟨w,second,d,_,eq⟩ := rest
        have both := left.temp (v := w) (i := cur+3) (by omega)
        have other := left.load second
        cases eq
        split
        · exact (both.bindByte item (by simpa [Machine.set,Wasm.store] using other)).temp right
        · exact (both.bindByte item (by simpa [Machine.set,Wasm.store] using byte)).temp fresh
      · cases rest
        exact (left.bindByte item (by simpa [Machine.set,Wasm.store] using byte)).temp fresh
    · obtain ⟨w,read,eq⟩ := Option.bind_eq_some_iff.mp step
      have tail := h.temp (v := w) (i := cur+3) (by omega)
      cases eq
      exact (tail.bindByte item (by simpa [Machine.set,Wasm.store] using h.load read)).temp right

end Safe

/-- The same machine state is reached after both executions. Only the
locals that were in scope at entry must remain known at exit. -/
private def Correct (slots : Nat) (known : List Nat) (word byte : Machine → Option Machine) :=
  ∀ {m out}, Safe slots known m → word m = some out →
    Safe slots known out ∧ byte m = some out

private theorem loop_ok {t : Traversal} {f g : Machine → Option Machine}
    (ok : allowed slots known t) (fresh : slots ≤ cur)
    (body : Correct slots (bindings t ++ known) f g) (k : Nat) :
    Correct slots known (loop p a t cur f k) (loop p a t cur g k) := by
  induction k with
  | zero =>
    intro m out safe run
    refine ⟨?_,run⟩
    rw [loop] at run
    split at run <;> cases run
    exact safe
  | succ k ih =>
    intro m out safe run
    rw [loop] at run ⊢
    split at run
    · next done =>
      cases run
      exact ⟨safe,by simp [done]⟩
    · next more =>
      rw [ite_eq_right more]
      simp only [bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨u,fee⟩,step,v,exec,rest⟩ := run
      obtain ⟨after,eq⟩ := body (safe.advance fresh ok step) exec
      simp only [step,bind,Option.bind_some,eq]
      split at rest
      · next stop =>
        cases rest
        exact ⟨after.forget,by simp [stop]⟩
      · next resume =>
        rw [ite_eq_right resume]
        exact ih (after.forget.next fresh t) rest

/-- On a hit the old value is a byte inside any replacement expression.
An absent replacement performs only the load and the two local writes. -/
private theorem update_ok {j : Expr} {e : Option Expr} {hit : Nat}
    (slot : i < p.slots) (ok : e.all (small (i::known))) (fresh : p.slots ≤ cur) :
    Correct p.slots known (execute p a (.update j i e hit) cur)
      (execute p a (.update j i (e.map clip) hit) cur) := by
  intro m out safe run
  simp only [execute,Machine.update] at run ⊢
  split at run <;> try contradiction
  next k _ =>
    have saved : Safe p.slots known (m.set cur k) := safe.temp fresh
    split at run
    · next inside =>
      rw [ite_eq_left inside]
      split at run <;> try contradiction
      next pos _ =>
        have old := saved.bindByte slot (saved.1 pos)
        cases e with
        | none =>
          cases run
          exact ⟨(old.forget (xs := [i])).set (.inr (by decide)), rfl⟩
        | some e =>
          simp only [Option.map] at run ⊢
          split at run <;> try contradiction
          next w value =>
            have byte := small_ok old.2 ok value
            simp only [clip_eval value byte]
            split at run <;> try contradiction
            next t written =>
              cases run
              have done := (old.put byte written).forget (xs := [i])
              exact ⟨done.set (.inr (by decide)), rfl⟩
    · next miss =>
      cases run
      exact ⟨saved.set (.inr (by decide)), by simp only [ite_eq_right miss]⟩

private theorem correct {b : Code} (ok : check p.slots known b) (fresh : p.slots ≤ cur) :
    Correct p.slots known (execute p a b cur) (execute p a (narrow b) cur) := by
  induction b generalizing cur known with
  | skip | stop =>
    intro m out safe run
    cases run
    exact ⟨safe,rfl⟩
  | set i e =>
    intro m out safe run
    refine ⟨?_,run⟩
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp run
    simp only [check,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact safe.set (ok.imp_right fun h => small_ok safe.2 h hw)
  | finish e =>
    intro m out safe run
    refine ⟨?_,run⟩
    obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp run
    unfold Machine.settle
    split
    · exact safe.temp (Nat.le_refl _)
    · exact safe.temp (Nat.le_succ _)
  | update j i e hit =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact update_ok ok.1 ok.2 fresh
  | emit e =>
    intro m out safe run
    obtain ⟨w,hw,write⟩ := Option.bind_eq_some_iff.mp run
    have byte := small_ok safe.2 ok hw
    refine ⟨safe.emit byte write,?_⟩
    simpa only [narrow,execute,clip_eval hw byte,Option.bind_some] using write
  | seq x y left right =>
    intro m out safe run
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,first,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨next,eq⟩ := left l fresh safe first
    simp only [narrow,execute,eq,Option.bind_some]
    split at rest
    · next stop =>
      cases rest
      exact ⟨next,by simp [stop]⟩
    · next resume =>
      rw [ite_eq_right resume]
      exact right r fresh next rest
  | branch e x y left right =>
    intro m out safe run
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨w,hw,arm⟩ := Option.bind_eq_some_iff.mp run
    simp only [narrow,execute,hw,bind,Option.bind_some]
    split at arm
    · next no => rw [ite_eq_left no]; exact right r fresh safe arm
    · next yes => rw [ite_eq_right yes]; exact left l fresh safe arm
  | probe r i e y n hit miss =>
    intro m out safe run
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨k,hk,arm⟩ := Option.bind_eq_some_iff.mp run
    simp only [narrow,execute,hk,bind,Option.bind_some]
    have saved : Safe p.slots known (m.set cur k) := safe.temp fresh
    dsimp only at arm
    split at arm
    · next yes =>
      obtain ⟨w,load,pass⟩ := Option.bind_eq_some_iff.mp arm
      have seen := saved.bindByte ok.1.1 (saved.load load)
      obtain ⟨done,eq⟩ := hit ok.1.2 fresh seen pass
      exact ⟨done.forget (xs := [i]), by simp only [ite_eq_left yes,load,Option.bind_some,eq]⟩
    · next no =>
      rw [ite_eq_right no]
      exact miss ok.2 fresh saved arm
  | loop t b ih =>
    intro m out safe run
    obtain ⟨tr,body⟩ := Bool.and_eq_true_iff.mp ok
    rw [execute] at run
    rw [narrow,execute]
    exact loop_ok tr fresh (ih body (Nat.le_trans fresh (Nat.le_add_right ..))) _
      (safe.start fresh t) run

theorem sound {b : Code} (ok : check p.slots known b) (fresh : p.slots ≤ cur)
    (mem : Bytes m.mem) (env : Known p.slots known m)
    (run : execute p a b cur m = some out) :
    Bytes out.mem ∧ Known p.slots known out ∧ execute p a (narrow b) cur m = some out := by
  obtain ⟨safe,eq⟩ := correct ok fresh ⟨mem,env⟩ run
  exact ⟨safe.1,safe.2,eq⟩

theorem body (ok : check p.slots [] p.body) (mem : Bytes m.mem)
    (run : Memory.run p m a = some out) :
    Bytes out.mem ∧ execute p a (narrow p.body) p.first (m.afterGates p) = some out := by
  obtain ⟨bytes,_,eq⟩ := sound (m := m.afterGates p) ok (Nat.le_of_lt (count_lt_first p)) mem
    (by simp [Known]) run
  exact ⟨bytes,eq⟩

end Lorenz.Plugin.Packed.Write
