import Proofs.AllowanceBytes
import Proofs.AllowanceGroup
import Proofs.AllowanceReport
import Lorenz.Plugin.Lookup.Usage

/-!
# One allowance lookup per distinct payee

The first pass validates and groups the batch. Its result controls which
lookups can run. Only a fully populated report reaches publication, using
the credits left after all the lookups.
-/
namespace Lorenz.Library.Allowance
open Plugin Scalar

/-- The admitted transaction, including the exact request log. -/
def model (batch : List Word) (control : Word) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) : Lookup.Receipt :=
  match group batch control with
  | none => Lookup.stopped .malformed
  | some xs =>
    let r := Lookup.fill spec lookup xs calls
    match r.result with
    | .stop why => Lookup.stopped why r.queries
    | .done ys =>
      ⟨r.queries, Delivery.finish {} (((report ys).map Publication.offer).getD .invalid)
        (r.remaining calls) host⟩

theorem action_of_group (e : Entry) (batch : List Word) (control : Word) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host)
    (reads : e.provider.readers.length = 1) (params : e.provider.params.length = 1)
    (offer : e.offer [batch] [control] = group batch control) :
    Lookup.action spec {} (.more e (.last last)) [batch] [control] calls lookup host =
      model batch control calls lookup host := by
  obtain ⟨_,last_provider,_⟩ := signature
  have send (ys : List Word) :
      Lookup.send (.last last) [] [] ys = ((report ys).map Publication.offer).getD .invalid := by
    rw [Lookup.send,Pipeline.offer,report_offer last last_provider]
  simp only [Lookup.action,reads,params,List.take_succ_cons,
    List.take_zero,List.drop_succ_cons,List.drop_zero,offer,model]
  cases group batch control with
  | none => rfl
  | some rows =>
    simp only [Lookup.after,send]
    cases (Lookup.fill spec lookup rows calls).result <;> rfl

theorem action (batch : List Word) (control : Word) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) :
    Lookup.action spec {} pipeline [batch] [control] calls lookup host =
      model batch control calls lookup host := by
  obtain ⟨provider,_,reads,params,_⟩ := signature
  exact action_of_group pricedFirst _ _ _ _ _ reads params (group_offer _ provider _ _)

/-- Reserve one shape check and four steps per complete triple that
fits the handoff, capped at the service limit of 256 records.
The intermediate and final scratch reservations each cost two cells per
input word, in addition to the original sample. -/
abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ n * (21*n + 48) + 41 + 4 * min 256 (2*n / 3) ≤ b.steps ∧ 5*n ≤ b.cells ∧ 1 ≤ b.frames

/-- The consumer, transfer and storage costs do not depend on how the
producer scans a batch. Only the inner visit price changes. -/
theorem price_of_rate (e : Entry) (rate : Nat) (h : 5 ≤ rate)
    (reads : e.provider.readers.length = 1) (front : e.wordIndex = none)
    (transfer : ∀ k, e.transferSteps k = 1 + 4 * min 256 (k / 3))
    (n : Nat) (control : Word)
    (p : e.quote [n] = ⟨n * (max 18 (rate*n + 13) + 9) + 25, n + 2*n, 1⟩) :
    (Pipeline.more e (.last last)).quote [n] [control] =
      ⟨n * (rate*n + 48) + 41 + 4 * min 256 (2*n / 3), 5*n, 1⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,back⟩ := signature
  have q := (prices (2*n)).2
  simp [Entry.quote] at p q
  have width : e.provider.widthAt [n] = 2*n := by omega
  simp only [Pipeline.quote,Pipeline.amounts,Pipeline.stages,reads,transfer,Pipeline.Scratch.two]
  simp [Entry.handoffWidth,front,back,width]
  have collapse : n * (max 18 (rate*n + 13) + 9) = n * (rate*n + 22) := by
    by_cases z : n = 0
    · simp [z]
    have := Nat.mul_le_mul_right n h
    rw [Nat.max_eq_right (by omega : 18 ≤ rate*n+13)]
  rw [collapse] at p
  simp only [Nat.mul_add] at p ⊢
  constructor <;> omega

theorem price (n : Nat) (control : Word) :
    pipeline.quote [n] [control] = ⟨n * (21*n + 48) + 41 + 4 * min 256 (2*n / 3), 5*n, 1⟩ := by
  obtain ⟨_,_,reads,_,_,_,_,_,front,_⟩ := signature
  exact price_of_rate pricedFirst 21 (by decide) reads front (fun _ => rfl) n control (prices n).1

theorem admitted (n : Nat) (control : Word) (b : Budget) :
    pipeline.admitted [n] [control] b = true ↔ Funded n b := by
  obtain ⟨_,_,_,_,limit,caps,_⟩ := signature
  rw [Pipeline.admitted_iff,price,limit,caps]
  simp [Within,span,Funded]

def decision (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) : Lookup.Receipt :=
  if Funded batch.length b then model batch control calls lookup host else Lookup.denied

theorem outcome (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) :
    Lookup.run spec {} pipeline [batch] [control] b calls lookup host =
      decision batch control b calls lookup host := by
  simp only [Lookup.run,sizes,List.map_cons,List.map_nil,admitted,action,decision]

/-- The bill covers the chosen lookup path and any host reply.
Borrowed cells and the frame are available again at settlement. -/
theorem usage (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) :
    let n := batch.length
    let u := Lookup.usage spec {} pipeline [batch] [control] b calls lookup host
    u.Fits b ∧ u.steps.peak ≤ n * (21*n + 48) + 41 + 4 * min 256 (2*n / 3) ∧
      u.cells.peak ≤ 5*n ∧ u.frames.peak ≤ 1 ∧
      u.remaining b = ⟨b.steps - u.steps.peak,b.cells,b.frames⟩ := by
  have h := Lookup.usage_bounded spec {} (.more first (.last last)) [batch] [control]
    b calls lookup host
  have same : Lookup.price spec {} (.more first (.last last)) = pipeline := by kernel_rfl
  simp only [same,sizes,List.map_cons,List.map_nil,price] at h
  exact ⟨h.2,h.1.1.1,h.1.2.1.1,h.1.2.2.1,
    (Lookup.usage_balance spec {} pipeline [batch] [control] b calls lookup host).2⟩

theorem staged {c bs ports q} (a : Pipeline.Certificate c bs ports q)
    (xs : List Word) (mem : Memory.Words) (count : c.readers = 1) (ok : Memory.Contains mem 0 xs) :
    Memory.Staged a.image.gate mem [xs] := by
  intro i hi
  change i < c.readers at hi
  rw [count] at hi
  have zero : i = 0 := by omega
  subst i
  simpa [Pipeline.Prepared.image,Pipeline.Prepared.gate,Plan.base,Stream.readAt] using ok

section
variable (batch : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (lookup : Lookup.Host) (host : Delivery.Host)
    (len : batch.length < 2^32)
    (loaded : Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch)
include len loaded

/-- The validated guest, with either unrestricted or watched memory,
returns the exact transaction receipt. A denied call need not have
initialized the input. All queries and publication share one balance. -/
theorem execute :
    let r := decision batch control (allowance steps cells frames) calls.toNat lookup host
    let fee := Lookup.complete (Lookup.tally spec lookup plan [batch] [control]
      steps cells frames calls) r
    let go := fun w => Lookup.invoke spec {} plan bytes mem [BitVec.ofNat 32 batch.length]
      steps cells frames calls [control] lookup host w
    let guard := Lookup.watch spec lookup calls pipeline plan [batch] [control]
    go [] = (some r,fee) ∧ go guard = (some r,fee) ∧ fee.Le cap.toCost ∧
      r.spent ≤ calls.toNat ∧ r.spent ≤ 257 := by
  obtain ⟨_,_,_,_,_,_,count,arity,_⟩ := signature
  have h := Lookup.deployed certificate [batch] [control] steps cells frames calls
    (by simpa [span,sizes]) count.symm arity.symm mem lookup host
    (fun gate => staged certificate batch mem count (loaded ((admitted ..).mp gate)))
    [control] (Or.inr rfl)
  simp only [sizes,List.map_cons,List.map_nil,outcome,bill] at h
  obtain ⟨plain,watched,fee,ceiling,quota,limit⟩ := h
  exact ⟨plain,watched,fee.trans ceiling,quota,limit⟩

def invoke := (Lookup.invoke spec {} plan bytes mem [BitVec.ofNat 32 batch.length]
  steps cells frames calls [control] lookup host).1

theorem receipt :
    invoke batch control steps cells frames calls mem lookup host =
      some (decision batch control (allowance steps cells frames) calls.toNat lookup host) :=
  congrArg Prod.fst (execute batch control steps cells frames calls mem lookup host len loaded).1

/-- A complete report requires one credit beyond the filled records.
The final host may still decline or interrupt after receiving it. -/
theorem offered (out : List Word) :
    (invoke batch control steps cells frames calls mem lookup host).bind
      (fun r => r.publication.sent) = some out ↔
      Funded batch.length (allowance steps cells frames) ∧
      ∃ rows filled, group batch control = some rows ∧
        (Lookup.fill spec lookup rows calls.toNat).result = .done filled ∧
        rows.length / 3 < calls.toNat ∧ report filled = some out := by
  obtain ⟨front,back,reads,params,_⟩ := signature
  simp only [receipt batch control steps cells frames calls mem lookup host len loaded,
    Option.bind_some,← outcome,Lookup.sent_iff,sizes,List.map_cons,List.map_nil,admitted]
  constructor
  · rintro ⟨paid,e,t,rows,filled,eq,grouped,done,credit,sent⟩
    obtain ⟨rfl,rfl⟩ := Pipeline.more.inj eq
    simp only [reads,params,List.take_succ_cons,List.take_zero,
      group_offer pricedFirst front] at grouped
    simp only [reads,params,List.drop_succ_cons,List.drop_zero,Pipeline.offer,
      report_offer last back] at sent
    exact ⟨paid,rows,filled,grouped,done,credit,sent⟩
  · rintro ⟨paid,rows,filled,grouped,done,credit,sent⟩
    refine ⟨paid,_,_,rows,filled,rfl,?_,done,credit,?_⟩
    · simp only [reads,params,List.take_succ_cons,List.take_zero,
        group_offer pricedFirst front,grouped]
    · simp only [reads,params,List.drop_succ_cons,List.drop_zero,Pipeline.offer,
        report_offer last back,sent]

end

end Lorenz.Library.Allowance
