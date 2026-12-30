import Lorenz.Proof
import Lorenz.Proof.Client

open Lorenz Lorenz.Named Lorenz.Store

def assign := vproc "assign" from
  "proc assign(saved dst, word value) returns (saved dst) { set dst = value; }"

/--
info: ∀ (dst : Saved) (value : BitVec 32) (free : Nat) (post : assign.api.Output → Prop),
  assign.casesOf (dst, value, ()) free post = post ({ value := value }, ())
-/
#guard_msgs (whitespace := lax) in
#lorenz_cases assign

-- The same equation can still be submitted manually.
example : ∀ (dst : Saved) (value : Word) (free : Nat) (post : assign.api.Output → Prop),
    assign.casesOf (dst, value, ()) free post = post (Saved.mk value, ()) := by
  kernel_rfl

/-- error: expected a Lorenz procedure export -/
#guard_msgs in
#lorenz_cases assign.provider

-- One reduction checks several results of different types.
example : (2 + 2 : Nat) = 4 ∧ (true && true) = true ∧ [1,2].length = 2 := by
  refine ⟨?_,?_,?_⟩
  kernel_rfls

-- A bad pair must leave both proof obligations open.
example : (0 + 1 : Nat) = 1 ∧ (1 : Nat) ≤ 2 := by
  constructor
  fail_if_success kernel_rfls
  · rfl
  · decide

-- A false equation cannot be hidden between true ones.
example (h : (2 : Nat) = 3) : (1 : Nat) = 1 ∧ (2 : Nat) = 3 ∧ (3 : Nat) = 3 := by
  refine ⟨?_,?_,?_⟩
  fail_if_success kernel_rfls
  · rfl
  · exact h
  · rfl

-- Open terms must stay in the local context.
example (n : Nat) : n + 0 = n := by
  fail_if_success kernel_rfls
  rfl

-- A clause readback carries a kernel proof, including an empty contract.
example : assign.api.clauses = [] := lorenz_clauses assign

def sameQuota := vproc "same" from
  "proc same(quota(R) q) ensures q.balance == q.balance {}"

example : sameQuota.api.clauses.map Fact.Clause.text =
    ["q.balance >= q.balance", "q.balance <= q.balance"] := by
  rw [lorenz_clauses sameQuota]
  rfl

/-- error: expected a Lorenz procedure export -/
#guard_msgs in
#check lorenz_clauses assign.provider

-- Keep the comparison unsigned, use the outer branch's hypothesis,
-- and leave the addition in the same 32-bit word type.
def bump := vproc "bump" from
  "proc bump(saved dst, word x, word y) returns (saved dst) {
     if x < y { if x < y { set dst = x + 1; } }
   }"

/--
info: ∀ (dst : Saved) (x y : BitVec 32) (free : Nat) (post : bump.api.Output → Prop),
  bump.casesOf (dst, x, y, ()) free post = if x < y then post ({ value := x + 1#32 }, ()) else post (dst, ())
-/
#guard_msgs (whitespace := lax) in
#lorenz_cases bump

-- Balance reads are words. Preserve the modular conversion in the proof
-- equation, including when the amount is exactly the maximum word.
def partition := vproc "partition" from
  "proc partition(quota(R) q) {
     if split q (q.balance + 1) as part { merge part into q; } else {}
   }"

/--
info: ∀ (q : Quota "R") (free : Nat) (post : partition.api.Output → Prop),
  partition.casesOf (q, ()) free post =
    Sum.elim (fun left => post (left.fst.merge left.snd, ())) (fun right => post (right, ()))
      (q.split (BitVec.toNat (BitVec.ofNat 32 q.balance + 1#32)))
-/
#guard_msgs (whitespace := lax) in
#lorenz_cases partition

example : True := by
  fail_if_success lorenz_cases
  trivial

private def library := "export setWord;
  proc setWord(saved dst, word value) returns (saved dst) { set dst = value; }
  proc hidden(saved dst) returns (saved dst) {}"

private def client := "use \"a\"; export copy;
  proc copy(saved dst, word value) returns (saved dst) { call setWord(dst, value); }"

private def graph : Named.Source := ⟨"b", [("a", library), ("b", client)]⟩
def copyWord := vproc "copy" from graph
def setWord := vproc "setWord" from library

/--
info: ∀ (env : Static.Providers) (dst : Saved) (value : BitVec 32) (free : Nat) (post : copyWord.api.Output → Prop),
  copyWord.body.casesOf env (dst, value, ()) free post =
    setWord.call env (dst, value, ()) fun setWord => post (setWord.fst.fst, ())
-/
#guard_msgs (whitespace := lax) in
#lorenz_cases copyWord using [setWord]

/-- error: missing Lorenz export for call to 'setWord' -/
#guard_msgs in
#lorenz_cases copyWord using [assign]

/-- error: duplicate Lorenz export for call to 'setWord' -/
#guard_msgs in
#lorenz_cases copyWord using [setWord, setWord]

-- Matching the name, fields and price is insufficient. The original
-- fallback in the generated equation must match the actual dependency.
def differentWord := vproc "setWord" from
  "proc setWord(saved dst, word value) returns (saved dst) { set dst = 0; }"

-- Force the kernel to compare two different checked bodies. A timeout or
-- missing export must not count as evidence that the fallback was rejected.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- error: (kernel) declaration type mismatch -/
#guard_msgs (substring := true) in
#lorenz_cases copyWord using [differentWord]

def written : Saved × Word × Unit → Nat → Saved × Unit → Prop :=
  fun (_, w, _) _ (dst, _) => dst.value = w

set_option maxRecDepth 4096 in
example {env : Static.Providers} (ok : setWord.assumes env written) :
    (copyWord.body.linked env).realizes written := by
  refine copyWord.certifyLinked ?_
  rintro ⟨dst,w,⟨⟩⟩ s
  lorenz_cases using [setWord]
  refine setWord.useLaw (law := written) ok ?_
  rintro ⟨_, _⟩ _ _ h
  exact h

example : (Source.single library).procedure "setWord" = embedded library "setWord" := rfl
example : (graph.procedure "hidden").isNone := by decide +kernel
example : (graph.procedure "setWord").isNone := by decide +kernel

private def invalid (files : List (String × String)) : Bool :=
  (Named.Source.project ⟨"b", files⟩).isNone

example : invalid [("b", client)] := by decide +kernel
example : invalid [("a", library), ("a", library), ("b", client)] := by decide +kernel
example : invalid [("a", "use \"b\";"), ("b", client)] := by decide +kernel
example : invalid [("a", library), ("b", "pool {}")] := by decide +kernel
example : invalid [("a", library), ("b", "use \"a\"; proc bad(saved x) returns (saved x)
  { call hidden(x); }")] := by decide +kernel
example : invalid [("a", library), ("b", "use \"a\"; proc bad(array x) returns (array x)
  { call setWord(x, 1); }")] := by decide +kernel

namespace Forward
open Lorenz.Static

-- A progress law depends on the actual entry balance.
def base := "proc tryIt(array x) returns ((pending | array) x) { issue x 1; }"
def grab := vproc "tryIt" from base
def source : Named.Source := ⟨"b", [("a", base),
  ("b", "use \"a\"; proc forward(array x) returns ((pending | array) x) { call tryIt(x); }")]⟩
def forward := vproc "forward" from source

example : forward.api.clauses = [] := lorenz_clauses forward

theorem cases : ∀ (env : Providers) (a : Buffer) (s : Nat) (post : forward.api.Output → Prop),
    forward.body.check Eq env (a,()) s post =
    grab.callAt env (a,()) s (fun r =>
      r.1.1.elim (fun p => post (.inl p, ())) (fun b => post (.inr b, ()))) := by
  kernel_rfl

def progress : grab.api.Law := fun (b,_) free (r,_) =>
  b.required 1 ≤ free → ∃ p, r = .inl p

theorem linked {env : Providers} (ok : grab.assumes env progress) :
    (forward.body.linked env).realizes progress := by
  refine forward.certifyAt ?_
  rintro ⟨a,⟨⟩⟩ s
  refine (cases env a s (progress (a,()) s)).mpr ?_
  apply grab.useLawAt ok
  rintro ⟨(_ | _),⟨⟩⟩ _ h <;> exact h

end Forward

namespace ClientCheck

def sample : Source := .single
  "pool steps 2 cells 1 frames 0 delivers () spends (Credit = 0)
     with (quota(Credit) q = 1) {}"

def allowed : Spending := [("Credit",1)]
def want : Claim := ⟨⟨2,1,0⟩,.exact [],[("Credit",.exact 0)]⟩

example : sample.checkPool allowed want = true := by decide +kernel
example : sample.checkPool [] want = false := by decide +kernel
example : sample.checkPool [("Credit",0)] want = false := by decide +kernel
example : sample.checkPool allowed { want with spends := [] } = false := by decide +kernel
example : sample.checkMinimum want.goal (some 1) = true := by decide +kernel
example : sample.checkMinimum want.goal (some 2) = false := by decide +kernel
example : sample.checkMinimum { want.goal with steps := 1 } none = true := by decide +kernel

-- A parse failure cannot establish impossibility. The declared root
-- must be the final file, even when all the source texts are valid.
example : (Source.single "pool {").checkMinimum want.goal none = false := by decide +kernel
example : ({ sample with root := "other" } : Source).checkPool allowed want = false := by decide +kernel

-- The selected body spends nothing, but a replacement can spend.
def weak : Source := .single
  "proc idle(quota(Credit) q) {}
   pool steps 3 cells 1 frames 1 delivers () spends (Credit = 0)
     with (quota(Credit) q = 1) { call idle(q); }"

def weakGoal : Claim := { want with budget := ⟨3,1,1⟩ }
example : weak.checkMinimum weakGoal.goal (some 1) = true := by decide +kernel
example : weak.checkPool allowed weakGoal = false := by decide +kernel

-- The budget and spending can be proved, but the promised array is missing.
def missing : Source := .single
  "pool steps 2 cells 1 frames 0 delivers ([7]) spends (Credit = 0)
     with (quota(Credit) q = 1) {}"
example : missing.checkPool allowed { want with observation := .exact [[7]] } = false := by decide +kernel

def hidden : Source := .single
  "proc keep(array a) ensures a.contents == a.contents { array b; drop b; }
   pool steps 40 cells 20 frames 1 delivers ([],[7,9]) {
     array a; push a 7; call keep(a); push a 9; drop a;
   }"

def answer : Claim := ⟨⟨40,20,1⟩,.exact [[],[7,9]],[]⟩

example : ∃ x : hidden.Client, Source.Guarantees x [] answer (.suffix [[7,9]]) := by
  apply Source.checkPool_sound
  decide +kernel
example : hidden.checkPool [] answer (.suffix [[9]]) = false := by decide +kernel
example : hidden.checkPool [] answer (.exact [[],[7,9]]) = false := by decide +kernel
example : hidden.checkPool [] answer (.first []) = false := by decide +kernel

def closed : Source := .single
  "pool steps 20 cells 12 frames 0 delivers ([7,9]) { array a; push a 7; push a 9; drop a; }"

def localOnly : Claim := ⟨⟨20,12,0⟩,.exact [[7,9]],[]⟩
example : closed.checkPool [] localOnly (.exact [[7,9]]) = true := by decide +kernel
example : closed.checkPool [] localOnly (.first [7]) = true := by decide +kernel
example : closed.checkPool [] localOnly (.first [9]) = false := by decide +kernel

-- A 65-word result exceeds a literal suffix. The length and repeated
-- value must be inferred, with the concrete goal supplied separately.
def repeated : Source := .single
  "pool steps 500 cells 300 frames 0 { array a; repeat 65 { push a 7; } drop a; }"

def series : Claim := ⟨⟨500,300,0⟩,.any,[]⟩
example : repeated.checkPool [] series (.suffix [List.replicate 65 7]) = true := by
  decide +kernel
example : repeated.checkPool [] series (.suffix [List.replicate 64 7]) = false := by
  decide +kernel

-- A provider releases a private buffer between the two public results.
-- The complete audit is linked. Only the public order is fixed by the API.
def visible : Source := .single
  "proc scratch() { array tmp; push tmp 17; drop tmp; }
   pool steps 40 cells 20 frames 1 publishes ([99],[23]) {
     array a; push a 99; publish a; call scratch();
     array b; push b 23; publish b;
   }"

def results : Claim := ⟨⟨40,20,1⟩,.published [[99],[23]],[]⟩

example : ∃ x : visible.Client, Source.Guarantees x [] results results.observation := by
  apply Source.checkPool_sound
  decide +kernel

example : visible.checkPool [] results (.published [[17],[23]]) = false := by decide +kernel
example : visible.checkPool [] results (.exact [[99],[17],[23]]) = false := by decide +kernel
example : visible.checkMinimum results.goal (some 2) = true := by decide +kernel
example : visible.checkMinimum { results.goal with observation := .suffix [[17],[23]] }
    (some 2) = true := by decide +kernel
example : visible.checkMinimum { results.goal with observation := .published [[17],[23]] }
    none = true := by decide +kernel

-- A client has enough room for the reservation on every run covered by
-- its header. The same payment and publication are false at two cells.
def charged : Source := .single
  "proc take(quota(Calls) q) ensures q.balance == q.balance - 1 {
     if split q 1 as fee { spend fee; } else {}
   }
   pool steps 16 cells 6 frames 1 publishes ([42]) spends (Calls = 1)
     with (quota(Calls) q = 1) {
     array out;
     reserve out 1 { fill out 42; call take(q); } else {}
     publish out;
   }"

def payment : Claim := ⟨⟨16,6,1⟩,.published [[42]],[("Calls",.exact 1)]⟩

example : ∃ x : charged.Client,
    Source.Guarantees x [("Calls",1)] payment payment.observation := by
  apply Source.checkPool_sound
  decide +kernel

example : charged.checkMinimum payment.goal (some 4) = true := by decide +kernel

-- Without the budget, both the empty publication and a zero debit must
-- remain possible. No assumption about successful allocation leaks out.
example : (charged.client?.map fun c =>
    let p := c.parsed
    (p.block.outputsFor .published).all (·.proves payment.observation) ||
    coversSpending p.pool.ranges payment.spends) = some false := by decide +kernel

end ClientCheck

namespace ProjectionCheck
open Lorenz.Static Lorenz.Fact

private def periodicLog (n : Nat) : Output :=
  Output.read (.pair (.words (.known (.lit n)) (some ⟨.copies [.lit 7,.lit 9],[.lit 7]⟩))
    (.known (.lit 0)))

example : (periodicLog 5).arrays = [[7,9,7,9,7]] := by decide +kernel

-- A length alone must never force unbounded materialization.
example : (periodicLog 4294967295).arrays = [] := by decide +kernel
example : (periodicLog 4294967295).complete = false := by decide +kernel

-- An interval containing several possible lengths does not fix a copy count.
example : (Output.read (.pair (.words (.atom (.lit 0) [.lit 8])
    (some ⟨.copies [.lit 7],[]⟩)) (.known (.lit 0)))).arrays = [] := by decide +kernel

end ProjectionCheck

def main : IO Unit := IO.println "Lorenz proof commands passed"
