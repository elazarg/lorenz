import Lorenz.Plugin.Code

/-!
# Local layout for a stream

Local 0 holds the first reader length. The four budget arguments follow
it, then the remaining reader lengths, word parameters and zero-initialized
stream locals. A repeated binding always refers to its first slot.
-/
namespace Lorenz.Plugin

def lengthToken (reader : String) : String := "len(" ++ reader ++ ")"

private def scanNames : Stream.Scan → List String → List String
  | .times _, rest | .rows .., rest => rest
  | .each _ x, rest => x :: rest
  | .zip _ _ x y, rest => x :: y :: rest
  | .merge _ _ x y _ item, rest => x :: y :: item :: rest

-- Accumulate in source order without copying the prefix at each sequence.
private def bindings : Stream.Block → List String → List String
  | .call c, rest => c.dest :: rest
  | .step (.assign x _), rest | .step (.countDown x), rest => x :: rest
  | .step (.update _ old _ hit), rest => old :: hit :: rest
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
  let inputs := f.readers.map lengthToken ++ f.params
  (inputs ++ ("$result" :: bindings f.body [])).eraseDups

def slot (keys : List String) (x : String) : Option Nat :=
  (keys.idxOf? x).map lenSlot

theorem slot_inj (keys : List String) : ∀ x y i,
    slot keys x = some i → slot keys y = some i → x = y := by
  intro x y i hx hy
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨k,hk,eq⟩ := Option.map_eq_some_iff.mp hy
  have same : k = j := by cases k <;> cases j <;> simp [lenSlot] at eq ⊢ <;> omega
  subst k
  obtain ⟨_,ex,_⟩ := List.idxOf?_eq_some_iff.mp hj
  obtain ⟨_,ey,_⟩ := List.idxOf?_eq_some_iff.mp hk
  exact ex.symm.trans ey

theorem slot_lt (keys : List String) : ∀ name i,
    slot keys name = some i → i < keys.length + 4 := by
  intro name i h
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
  have bound := (List.idxOf?_eq_some_iff.mp hj).choose
  cases j <;> simp only [lenSlot] <;> omega

theorem slot_skips_budgets (keys : List String) (name : String) (i : Nat)
    (h : slot keys name = some i) : i = 0 ∨ 5 ≤ i := by
  obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases j <;> simp [lenSlot]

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

/-- Source frames put parameters first. Swapping disjoint blocks preserves
every lookup, including misses for locals that start at zero. -/
private theorem lookup_swap (x : String) (left right : List String)
    (a b : List Wasm.Word) (distinct : (left ++ right).Nodup) :
    ((right.zip b) ++ (left.zip a)).lookup x = ((left.zip a) ++ (right.zip b)).lookup x := by
  have miss (keys : List String) (values : List Wasm.Word) (fresh : x ∉ keys) :
      (keys.zip values).lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p mem
    exact bne_iff_ne.mpr fun eq => fresh (eq.symm ▸ (List.of_mem_zip mem).1)
  rw [List.lookup_append, List.lookup_append]
  by_cases h : x ∈ left
  · have absent : x ∉ right := fun hx => (List.nodup_append.mp distinct).2.2 x h x hx rfl
    simp [miss right b absent]
  · simp [miss left a h]

private theorem arguments_get (ns : List Nat) (args : List Wasm.Word)
    (steps cells frames calls : Wasm.Word) (positive : 0 < ns.length) (i : Nat) :
    (arguments ns args steps cells frames calls)[lenSlot i]? =
      (ns.map (BitVec.ofNat 32) ++ args)[i]? := by
  cases ns with
  | nil => simp at positive
  | cons k ks => cases i <;> simp [arguments,lenSlot,Nat.add_comm 5]

theorem readers_fit (f : Stream.Func)
    (distinct : (f.readers.map lengthToken ++ f.params).Nodup) :
    f.readers.length + 4 ≤ (names f).length + 4 := by
  simp only [names,List.eraseDups_append,keep distinct,List.length_append,List.length_map]
  omega

theorem initial_ok (f : Stream.Func) (rs : Stream.Readers) (args : List Wasm.Word)
    (steps cells frames calls : Wasm.Word)
    (count : rs.length = f.readers.length) (arity : args.length = f.params.length)
    (distinct : (f.readers.map lengthToken ++ f.params).Nodup) (positive : 0 < f.readers.length) :
    ∀ name i, slot (names f) name = some i →
      (initial rs args steps cells frames calls).env i = (f.start rs args).env name := by
  intro name i hit
  simp only [names,List.eraseDups_append,keep distinct] at hit
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hit
  let lens := (sizes rs).map (BitVec.ofNat 32)
  have len : (f.readers.map lengthToken).length = lens.length := by simp [lens,count]
  have total : (lens ++ args).length = (f.readers.map lengthToken ++ f.params).length := by
    simp only [List.length_append,len,arity]
  rw [initial_env]
  unfold Scalar.values Stream.Frame.env
  rw [arguments_get _ _ _ _ _ _ (by simpa [count] using positive),
    ← lookup_zip _ _ _ total _ _ hj, List.zip_append len, ← lookup_swap _ _ _ _ _ distinct]
  simp only [lens,sizes,List.map_map,List.zip_map,Stream.Func.start,Stream.Frame.start]
  rfl

end Lorenz.Plugin
