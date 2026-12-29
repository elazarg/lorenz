import Lorenz.Plugin.Code
import Lorenz.Stream.Model

/-!
# Local layout for a single-reader stream

Local 0 holds the reader length. The four budget arguments follow it.
Word parameters and zero-initialized stream locals occupy the remaining
positions. A repeated binding always refers to its first slot.
-/
namespace Lorenz.Plugin

def lengthToken (reader : String) : String := "len(" ++ reader ++ ")"

private def scanNames : Stream.Scan → List String → List String
  | .each _ x, rest => x :: rest
  | .zip _ _ x y, rest => x :: y :: rest
  | .merge _ _ x y _ item, rest => x :: y :: item :: rest

-- Accumulate in source order without copying the prefix at each sequence.
private def bindings : Stream.Block → List String → List String
  | .step (.assign x _), rest => x :: rest
  | .step (.advance scan), rest => scanNames scan rest
  | .skip, rest | .step _, rest => rest
  | .seq a b, rest => bindings a (bindings b rest)
  | .branch test yes no, rest =>
    let tail := bindings yes (bindings no rest)
    match test with
    | .cond _ | .running => tail
    | .probe _ _ x => x :: tail
  | .scan scan body, rest => scanNames scan (bindings body rest)

def names (f : Stream.Func) : List String :=
  let inputs := lengthToken (f.readers.headD "") :: f.params
  (inputs ++ ("$result" :: bindings f.body [])).eraseDups

private def physical : Nat → Nat
  | 0 => 0
  | i+1 => 5+i

def slot (keys : List String) (x : String) : Option Nat :=
  (keys.idxOf? x).map physical

theorem slot_inj (keys : List String) : ∀ x y i,
    slot keys x = some i → slot keys y = some i → x = y := by
  intro x y i hx hy
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨k,hk,eq⟩ := Option.map_eq_some_iff.mp hy
  have same : k = j := by cases k <;> cases j <;> simp [physical] at eq ⊢ <;> omega
  subst k
  obtain ⟨_,ex,_⟩ := List.idxOf?_eq_some_iff.mp hj
  obtain ⟨_,ey,_⟩ := List.idxOf?_eq_some_iff.mp hk
  exact ex.symm.trans ey

theorem slot_lt (keys : List String) : ∀ name i,
    slot keys name = some i → i < keys.length + 4 := by
  intro name i h
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
  have bound := (List.idxOf?_eq_some_iff.mp hj).choose
  cases j <;> simp only [physical] <;> omega

theorem slot_skips_budgets (keys : List String) (name : String) (i : Nat)
    (h : slot keys name = some i) : i = 0 ∨ 5 ≤ i := by
  obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases j <;> simp [physical]

def initial (xs args : List Wasm.Word) (steps cells frames calls : Wasm.Word) : State :=
  { params := Scalar.values ([BitVec.ofNat 32 xs.length,steps,cells,frames,calls] ++ args) }

@[simp] theorem initial_env (xs args : List Wasm.Word) (steps cells frames calls : Wasm.Word) :
    (initial xs args steps cells frames calls).env =
      Scalar.values ([BitVec.ofNat 32 xs.length,steps,cells,frames,calls] ++ args) := by
  funext i
  simp [initial,State.env]

private theorem keep {keys : List String} (ok : keys.Nodup) : keys.eraseDups = keys := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    have eq : xs.filter (fun y => !(y == x)) = xs := by
      apply List.filter_eq_self.mpr
      intro y hy
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
      exact fun e => fresh (e ▸ hy)
    rw [List.eraseDups_cons,eq,ih tail]

-- Beyond the parameter prefix both lookups return none. The source and
-- target environments then supply the same default word, zero.
private theorem lookup_zip (params tail : List String) (args : List Wasm.Word)
    (arity : args.length = params.length) (x : String) (i : Nat)
    (hit : (params ++ tail).idxOf? x = some i) :
    (params.zip args).lookup x = args[i]? := by
  induction params generalizing args i with
  | nil =>
    simp at arity
    simp [arity]
  | cons p ps ih =>
    cases args with
    | nil => simp at arity
    | cons a as =>
      simp only [List.length_cons,Nat.succ.injEq] at arity
      rw [List.cons_append,List.idxOf?_cons] at hit
      by_cases same : p = x
      · subst p
        simp at hit
        simp [← hit]
      · rw [ite_eq_right (by simpa using same)] at hit
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hit
        simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm same),ih as arity j hj]

theorem initial_ok (f : Stream.Func) (reader : String) (xs args : List Wasm.Word)
    (steps cells frames calls : Wasm.Word) (one : f.readers = [reader])
    (distinct : (lengthToken reader :: f.params).Nodup) (arity : args.length = f.params.length) :
    ∀ name i, slot (names f) name = some i →
      (initial xs args steps cells frames calls).env i = (f.start [xs] args).env name := by
  intro name i hit
  simp only [names,one,List.headD_cons,List.eraseDups_append,keep distinct] at hit
  rw [List.cons_append] at hit
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [List.idxOf?_cons] at hj
  simp only [initial_env,Scalar.values,Stream.Func.start,Stream.Frame.start,one,Stream.Frame.env,
    List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,List.lookup_append]
  by_cases same : lengthToken reader = name
  · subst name
    simp at hj
    subst j
    have empty : (f.params.zip args).lookup (lengthToken reader) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      have mem := List.mem_map_of_mem (f := Prod.fst) hp
      rw [List.map_fst_zip (Nat.le_of_eq arity.symm)] at mem
      exact bne_iff_ne.mpr fun e => (List.nodup_cons.mp distinct).1 (e ▸ mem)
    rw [empty]
    simp [physical,lengthToken]
  · rw [ite_eq_right (by simpa using same)] at hj
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hj
    rw [lookup_zip _ _ _ arity _ _ hk]
    have ne := beq_eq_false_iff_ne.mpr (Ne.symm same)
    unfold lengthToken at ne
    simp [physical,Nat.add_comm 5,List.lookup_cons,ne]

end Lorenz.Plugin
