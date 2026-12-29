import Lorenz.Ledger

/-!
# Reading a quota balance as a word

A quota holds a natural number. At every primitive reached from a
parsed pool each local balance fits in a 32-bit word. The observation
below is used only in the proof. It costs no runtime space and adds
nothing to a caller's trace.
-/
namespace Lorenz.Named
open Static Store Ledger

namespace Grant

theorem absent {gs : List Grant} {tag : String} (h : tag ∉ gs.map Grant.tag) :
    amountFor tag gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp only [amountFor,List.map_cons,List.sum_cons,ite_eq_right (Ne.symm h.1),
      Nat.zero_add]
    exact ih h.2

theorem individual {gs : List Grant} (unique : (gs.map Grant.tag).Nodup)
    {g : Grant} (mem : g ∈ gs) : amountFor g.tag gs = g.amount := by
  induction gs with
  | nil => contradiction
  | cons first gs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    simp only [amountFor,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | found
    · rw [ite_eq_left rfl, show (gs.map _).sum = 0 from absent fresh, Nat.add_zero]
    · have ne : first.tag ≠ g.tag := fun e => fresh (List.mem_map.mpr ⟨g,found,e.symm⟩)
      rw [ite_eq_right ne, Nat.zero_add]
      exact ih rest found

theorem Valid.word {gs : List Grant} (v : Valid gs) (tag : String) : amountFor tag gs < 2^32 := by
  by_cases h : tag ∈ gs.map Grant.tag
  · obtain ⟨g,mem,rfl⟩ := List.mem_map.mp h
    rw [individual v.tags mem]
    exact v.amounts _ mem
  · rw [absent h]
    decide

end Grant

theorem Parsed.valid_grants {root : Modules.Project} (p : Parsed root) :
    Grant.Valid p.pool.grants := by
  obtain ⟨_,_,_,_,_,ok,_⟩ := p.quotas
  exact Grant.parse_valid ok

/-- With a parsed declaration the accounting law is also exact for
one individual line, including a line declaring a zero balance. -/
theorem Parsed.grant_paid {root : Modules.Project} (p : Parsed root)
    (env : Providers) (s : Nat) {g : Grant} (mem : g ∈ p.pool.grants) :
    let es := (p.block.link env).history sem observe () s
    total spend g.tag es + total returned g.tag es = g.amount :=
  (p.pool.settles env s g.tag).2.trans (Grant.individual p.valid_grants.tags mem)

end Lorenz.Named

namespace Lorenz.Static
open Store Ledger

/-- Inspect primitive inputs carrying quotas. In particular, evaluating
a word expression or guard uses an edit whose input is its environment.
The structural operations only rearrange these values. -/
def ownerInputs : Observer Op ((k : Kind) × k.denote)
  | _, _, .edit (a := k) _, x, _, _ => some ⟨k,x⟩
  | _, _, .splitQuota t, x, _, _ => some ⟨.pair (.quota t) .word,x⟩
  | _, _, .mergeQuota t, x, _, _ => some ⟨.pair (.quota t) (.quota t),x⟩
  | _, _, .spend t, x, _, _ | _, _, .settle t, x, _, _ => some ⟨.quota t,x⟩
  | _, _, _, _, _, _ => none

variable {α β : Type} {i : Account α} {j : Account β}

private theorem primitive_input (op : Op α β) (x : α) (s : Nat) (tag : String)
    {item} (mem : item ∈ (Prog.prim op).history sem ownerInputs x s) :
    item.1.measure.units item.2 tag ≤ (inputSize op).units x tag := by
  cases op <;> simp [Prog.history,ownerInputs] at mem <;> subst item <;> exact Nat.le_refl _

/-- The current input may see only part of the state. Each such
quantity is bounded by the incoming balance plus grants. -/
theorem Shape.input_bound {p : Prog Op α β} (h : Shape i j p)
    (a : α) (s : Nat) (tag : String) {item} (mem : item ∈ p.history sem ownerInputs a s) :
    item.1.measure.units item.2 tag ≤ i.units a tag + total grant tag (p.history sem observe a s) := by
  induction h generalizing s with
  | skip | tick | swap | unit | ununit | assoc | dist | inl | inr => contradiction
  | prim op => exact Nat.le_trans (primitive_input op _ _ _ mem) (Nat.le_add_right _ _)
  | seq hp _ ih ik =>
    have cost := (hp.accounts a s tag).balance
    simp only [Prog.history,List.mem_append,Ledger.append] at mem ⊢
    rcases mem with l | r
    · have := ih _ _ l
      omega
    · have := ik _ _ r
      omega
  | first _ ih =>
    obtain ⟨a,c⟩ := a
    simp only [Prog.history,pair] at mem ⊢
    have := ih a s mem
    omega
  | branch _ _ ih ik =>
    cases a with
    | inl x => exact ih x s mem
    | inr y => exact ik y s mem
  | @loop _ body n _ hb ih =>
    simp only [Prog.history] at mem ⊢
    induction n generalizing a s with
    | zero => contradiction
    | succ n rest =>
      have cost := (hb.accounts a s tag).balance
      simp only [Prog.historyLoop,List.mem_append,Ledger.append] at mem ⊢
      rcases mem with l | r
      · have := ih _ _ l
        omega
      · have := rest _ _ r
        omega
  | call _ ih => exact ih a s mem

/-- The conversion used by `Named.env` is exact at every quota leaf,
including a leaf inside a package, a selected summand or a seal. -/
def Kind.Readable : (k : Kind) → k.denote → Prop
  | .quota _, q => (BitVec.ofNat 32 q.balance).toNat = q.balance
  | .pair i j, v => i.Readable v.1 ∧ j.Readable v.2
  | .sum i j, v => v.elim i.Readable j.Readable
  | .sealed _ k, v => k.Readable v
  | _, _ => True

theorem Kind.readable (k : Kind) (x : k.denote)
    (small : ∀ tag, k.measure.units x tag < 2^32) : k.Readable x := by
  induction k with
  | quota t =>
    have h := small t
    simp [measure,quotaSize] at h
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)
  | pair _ _ left right =>
    simp only [measure,Static.pair] at small
    exact ⟨left _ (fun t => Nat.lt_of_le_of_lt (Nat.le_add_right ..) (small t)),
      right _ (fun t => Nat.lt_of_le_of_lt (Nat.le_add_left ..) (small t))⟩
  | sum _ _ left right =>
    cases x with
    | inl a => exact left a small
    | inr b => exact right b small
  | sealed _ _ ih => exact ih x small
  | _ => trivial

end Lorenz.Static

namespace Lorenz.Named
open Static Store Ledger

/-- No input to a primitive, even inside a called implementation, can
contain more units of any one kind than the parsed grant. -/
theorem Parsed.input_units {root : Modules.Project} (p : Parsed root)
    (bindings : Providers) (s : Nat) {item}
    (seen : item ∈ (p.block.link bindings).history sem ownerInputs () s) (tag : String) :
    item.1.measure.units item.2 tag ≤ Grant.amountFor tag p.pool.grants := by
  have bounded := (p.block.shaped bindings).input_bound () s tag seen
  exact Nat.le_trans bounded (Nat.le_of_eq ((Nat.zero_add _).trans (p.pool.settles bindings s tag).1))

theorem Parsed.balance_words {root : Modules.Project} (p : Parsed root)
    (bindings : Providers) (s : Nat) {item}
    (seen : item ∈ (p.block.link bindings).history sem ownerInputs () s) :
    item.1.Readable item.2 :=
  item.1.readable _ fun t => Nat.lt_of_le_of_lt (p.input_units bindings s seen t) (p.valid_grants.word t)

/-- A visible quota binding. Earlier bindings must leave the selected
word name available. No restriction on the surrounding owners is needed. -/
inductive HasQuota (key : String) {tag : String} (q : Quota tag) :
    (xs : Fields) → Value xs → Prop where
  | here {xs : Fields} {v : Value xs} :
      HasQuota key q ((key,.quota tag) :: xs) (q,v)
  | later {name : String} {k : Kind} {x : k.denote} {xs : Fields} {v : Value xs} :
      s!"{key}.balance" ∉ names [(name,k)] → HasQuota key q xs v →
      HasQuota key q ((name,k) :: xs) (x,v)

theorem HasQuota.read {key tag : String} {q : Quota tag} {xs : Fields} {v : Value xs}
    (h : HasQuota key q xs v) (ok : (layout xs).Readable v) :
    (env xs v s!"{key}.balance").toNat = q.balance := by
  induction h with
  | here => simpa only [env,Scalar.put,ite_true,Kind.Readable] using ok.1
  | @later name k x xs v free _ ih =>
    have read := ih ok.2
    cases k <;> simp [names] at free <;> simp [env,bindBuffer,Scalar.put,free,read]

/-- A split requesting the visible balance can take the entire amount.
A further arithmetic operation in the request can still wrap. -/
theorem Parsed.split_balance {root : Modules.Project} (p : Parsed root)
    (bindings : Providers) (s : Nat) {key tag : String} {q : Quota tag}
    {xs : Fields} {v : Value xs} (binding : HasQuota key q xs v)
    (seen : ⟨layout xs,v⟩ ∈ (p.block.link bindings).history sem ownerInputs () s) :
    q.split (env xs v s!"{key}.balance").toNat = .inl (⟨0⟩,q) := by
  rw [binding.read (p.balance_words bindings s seen)]
  exact Quota.split_iff.mpr ⟨Nat.le_refl _,(Nat.sub_self _).symm,rfl⟩

end Lorenz.Named
