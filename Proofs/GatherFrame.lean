import Proofs.GatherFrameBytes

/-!
# One complete, ordered frame or no call

Gather counts misses. The count is a word, so the input length matters
for interpreting zero. The encoder's return word counts payload words,
and its output already includes a terminator for an empty selection.
-/
namespace Lorenz.Library.GatherFrame
open Plugin Scalar Lorenz.Stream

abbrev Funded (t n : Nat) (b : Budget) : Prop :=
  t ≤ 4096 ∧ n ≤ 4096 ∧ 18 * max t n + 26 ≤ b.steps ∧
    t + n + 3 * max t n + 2 ≤ b.cells ∧ 1 ≤ b.frames

theorem price (t n : Nat) :
    chain.quote [t,n] =
      ⟨18 * max t n + 26, t + n + 3 * max t n + 2, 1⟩ := by
  obtain ⟨_,cut,_⟩ := signature
  obtain ⟨s,w,u,v,a,b,c,d⟩ := rates
  simp [Chain.quote,cut,Func.costAt,Func.widthAt,amount,s,w,u,v,a,b,c,d,Loan.Bound.eval]
  constructor <;> omega

private theorem flat : chain.caps = [] := by kernel_rfl

theorem admitted (t n : Nat) (b : Budget) :
    chain.admitted [t,n] b = true ↔ Funded t n b := by
  rw [Chain.admitted_iff, signature.1, price]
  simp [Within, flat, Funded, span, Nat.max_le, and_assoc]

private theorem complete_run (f : Func) (rs : Readers) (closed : f.body.exits = false) :
    (f.accept complete).run rs [] = ((f.run rs []).1,flag ((f.run rs []).2 == 0)) := by
  rw [Func.run_accept _ _ _ _ closed]
  rfl

private theorem gather (table keys : List Word) (small : keys.length < 2^32) :
    chain.first.provider.run [table,keys] [] =
      (Gather.values table keys, flag (Gather.valid table keys)) := by
  obtain ⟨_,_,_,_,_,first,_⟩ := signature
  rw [first, complete_run _ _ (by kernel_rfl), GatherCount.run]
  have ok := GatherCount.misses_eq_zero table keys small
  exact Prod.ext rfl (congrArg flag (Bool.eq_iff_iff.mpr (beq_iff_eq.trans ok)))

private theorem frame (xs : List Word) :
    chain.last.provider.run [xs] [] = (Frames.frame xs,1) := by
  obtain ⟨_,_,_,_,_,_,last⟩ := signature
  rw [last, Func.run_accept _ _ _ _ (by kernel_rfl)]
  have enc := Frames.encode_eq xs
  unfold Frames.encode at enc
  rw [enc]
  rfl

def decision (table keys : List Word) (b : Budget) : Publication :=
  if Funded table.length keys.length b then
    if Gather.valid table keys then .offer (Frames.frame (Gather.values table keys))
    else .invalid
  else .denied

theorem outcome (table keys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    chain.run [table,keys] [] b calls host = (decision table keys b).finish calls host := by
  obtain ⟨_,cut,params,_⟩ := signature
  simp only [Chain.run, sizes, List.map_cons, List.map_nil, admitted, cut, params, decision]
  split
  · rename_i ok
    have small := Nat.lt_of_le_of_lt ok.2.1 (show 4096 < 2^32 by decide)
    simp only [List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      gather _ _ small,frame,settle_eq]
    cases Gather.valid table keys <;> simp [flag,Publication.finish]
  · rfl

/-- The attempt reaches the host exactly when the index vector is
entirely in bounds and both the budget and one credit are available. -/
theorem sent_iff (table keys : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) (out : List Word) :
    (chain.run [table,keys] [] b calls host).sent = some out ↔
      Funded table.length keys.length b ∧ (∀ i ∈ keys, i.toNat < table.length) ∧
      0 < calls ∧ out = Frames.frame (Gather.values table keys) := by
  rw [outcome, ← Gather.valid_iff]
  by_cases paid : Funded table.length keys.length b
  · rw [decision, ite_eq_left paid, and_iff_right paid]
    cases Gather.valid table keys <;> by_cases credit : 0 < calls <;>
      simp [credit, Publication.finish]
    exact eq_comm
  · simp [decision,paid,Publication.finish]

theorem empty (table : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool)
    (paid : Funded table.length 0 b) (credit : 0 < calls) :
    (chain.run [table,[]] [] b calls host).sent = some [0,1] :=
  (sent_iff ..).mpr ⟨paid,by simp,credit,rfl⟩

/-- Decoding any attempted frame recovers exactly the requested table
positions in order, including repeats. Host refusal does not undo it. -/
theorem decoded {table keys : List Word} {b : Budget} {calls : Nat}
    {host : List Word → Bool} {out : List Word}
    (sent : (chain.run [table,keys] [] b calls host).sent = some out) :
    (Frames.decode out).2 = 1 ∧
      ∀ j : Nat, (Frames.decode out).1[j]? = keys[j]?.bind fun i => table[i.toNat]? := by
  obtain ⟨_,ok,_,eq⟩ := (sent_iff ..).mp sent
  rw [eq, Frames.decode_frame]
  exact ⟨rfl,Gather.lookup table keys ((Gather.valid_iff ..).mpr ok)⟩

theorem execute (table keys : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (t : table.length < 2^32) (n : keys.length < 2^32)
    (loaded : Funded table.length keys.length (allowance steps cells frames) →
      Memory.Contains mem 0 table ∧ Memory.Contains mem 4096 keys) :
    deployed.Executes table keys [] steps cells frames calls mem host
      ((decision table keys (allowance steps cells frames)).finish calls.toNat host) := by
  obtain ⟨limit,_,_,count,arity,_⟩ := signature
  unfold chain at limit count arity
  have gate := admitted table.length keys.length (allowance steps cells frames)
  have ran := outcome table keys (allowance steps cells frames) calls.toNat host
  have uniform := flat
  unfold chain at gate ran uniform
  exact deployed.execute_pair (stride := 4096)
    (funded := Funded table.length keys.length (allowance steps cells frames))
    table keys [] steps cells frames calls mem host t n count arity limit uniform
    gate ran loaded

end Lorenz.Library.GatherFrame
