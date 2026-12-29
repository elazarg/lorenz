import Lorenz.Loan.Compare
import Lorenz.Loan.Address

/-!
# Lowering fixed-length loans to the core

A source branch becomes a sum elimination. Every visit uses the core loop,
including heap walks. A resolved earlier function is expanded under a fresh
scope. The uniform core quote equals the symbolic formula. Specializing
the probe count to each source at execution only reduces that quote.
-/

namespace Lorenz.Loan
open Scalar

inductive Block where
  | skip
  | act (a : Action)
  | seq (x y : Block)
  | branch (t : Test) (yes no : Block)
  | loop (kind : Loop) (body : Block)
  | partition (query : Query)
  | inlineCall (call : Call) (body : Block)
  deriving Repr

/-- Resolve a formal array of an inlined loan to its source in the caller.
The mutable target may be narrowed dynamically, so it retains its caller's
upper bound. An absent formal has size zero and can use any upper bound. -/
def Call.source (c : Call) : Input → Input
  | .target => .target
  | .reader i => (c.readers[i]?.map Prod.snd).getD .target

namespace Block

def noWriteback (l : Loop) : Bool :=
  match l.src, l.mode with
  | .target, .each .. => false
  | _, _ => true

/-- A successful check rules out all writes to the primary array. -/
def readOnly : Block → Bool
  | .skip | .partition _ => true
  | .act (.store ..) | .act (.swap ..) => false
  | .act _ => true
  | .seq a b | .branch _ a b => a.readOnly && b.readOnly
  | .loop l body => noWriteback l && body.readOnly
  | .inlineCall _ body => body.readOnly

/-- Every explicit access needs independent positional evidence. The
continuation of a branch or loop cannot retain a temporary binding. -/
def indexOK (g : Bounds) : Block → Bool
  | .skip => true
  | .act a => a.valid g
  | .seq a b => a.indexOK g && b.indexOK g
  | .branch t a b => t.allowed g && a.indexOK (t.bindings g) && b.indexOK g
  | .loop l x => l.allowed g && x.indexOK (l.bindings g)
  | .partition q => free g q.result
  | .inlineCall c x => c.allowed g && x.indexOK []

/-- The executable quote follows the expanded body. The interface quote
stops at each inlined call and uses the callee's published price. -/
def compute (useBills : Bool) : Block → Bound
  | .skip => .lit 0
  | .act a => .lit a.cost
  | .seq x y => (compute useBills x).plus (compute useBills y)
  | .branch t yes no => (Bound.lit t.cost).plus
      ((compute useBills yes).choice (compute useBills no))
  | .loop l body => .add (.mul ((Bound.lit 1).plus (compute useBills body)) l.limit) (.lit l.setup)
  | .partition q => .add (.mul (.lit q.cost) .depth) (.lit 2)
  | .inlineCall c body => (Bound.lit (c.args.cost + 1)).plus
      (if useBills then c.bill else compute useBills body)

def bound (b : Block) := b.compute false

abbrev Program (len : Nat) := Prog (Op len) (State len) (State len)

/-- Assign probes using the initialized length of each source. The same
lowering also serves the public quote with a uniform upper bound. -/
def compileFor (len : Nat) : Block → (Input → Nat) → Program len
  | .skip, _ => .skip
  | .act a, _ => .prim (.act a)
  | .seq x y, sizes =>
    .seq (x.compileFor len sizes) (.seq (.prim .active) (.branch (y.compileFor len sizes) .skip))
  | .branch t yes no, sizes =>
    .seq (.prim (.test t)) (.branch (yes.compileFor len sizes) (no.compileFor len sizes))
  | .loop l body, sizes =>
    let visit : Program len := .seq (.prim (.visit l))
      (.branch (.seq (body.compileFor len sizes) (.prim (.advance l))) .skip)
    .seq (.prim (.startLoop l))
      (.seq (.first (.loop (l.limit.eval (sizes l.src)) visit)) (.prim .endLoop))
  | .inlineCall c body, sizes =>
    let inner := body.compileFor len (fun src => sizes (c.source src))
    .seq (.prim (.enter c)) (.seq (.first inner) (.prim (.leave c.result)))
  | .partition q, sizes =>
    .seq (.prim (.beginSearch q))
      (.seq (.loop (bits (sizes q.src)) (.prim (.probe q))) (.prim (.finishSearch q)))

/-- The uniform schedule used to check a public formula at size n. -/
def compile (len n : Nat) (b : Block) : Program len :=
  b.compileFor len (fun _ => n)

theorem partition_run (q : Query) {len : Nat} (n : Nat) (s : State len) (space : Nat) :
    (((partition q).compile len n).run sem s space).1 =
      s.report q (Window.seek (s.accepts q) (bits n) ⟨0,s.size q.src⟩).lo := by
  have step (m : Nat) (w : Window) (k : Nat) :
      (Prog.iter ((Prog.prim (.probe (len := len) q)).run sem) m (s,w) k).1 =
        (s, Window.seek (s.accepts q) m w) := by
    induction m generalizing w k with
    | zero => rfl
    | succ m ih =>
      rw [Prog.iter, Prog.thenRun, Window.seek]
      exact ih _ _
  simp only [Prog.run, sem] at step
  simp only [compile, compileFor, Prog.run, Prog.thenRun, sem, step]

/-- The query returns the first position at which a prefix predicate
fails. The word result saturates at the largest representable position. -/
theorem partition_spec (q : Query) {len n cut : Nat} (s : State len) (space : Nat)
    (shape : ∀ i, i < s.size q.src → (s.accepts q i = true ↔ i < cut))
    (valid : cut ≤ s.size q.src) (bound : s.size q.src ≤ n) :
    (((partition q).compile len n).run sem s space).1 = s.report q cut := by
  rw [partition_run, Window.seek_spec shape valid bound]

private theorem tick_join (a b : Nat) :
    (Usage.tick a).join (.tick b) = .tick (max a b) := by
  simp [Usage.join, Usage.tick, Demand.join, Demand.ofGate, Demand.zero,
    Nat.max_def, Int.max_def]
  split <;> rfl

theorem quote (p : Block) (len n : Nat) :
    (p.compile len n).quote price = Usage.tick (p.bound.eval n) := by
  unfold bound compile
  have zero : Usage.zero = Usage.tick 0 := rfl
  induction p with
  | skip | act => rfl
  | seq x y hx hy =>
    simp only [compileFor, Prog.quote, price, hx, hy, zero, tick_join, Nat.max_zero,
      Usage.tick_seq, Nat.zero_add, compute, Bound.eval_plus]
  | branch t yes no hy hn =>
    simp only [compileFor, Prog.quote, price, hy, hn, tick_join, Usage.tick_seq, compute,
      Bound.eval_plus, Bound.eval_choice, Bound.eval]
  | loop l body ih =>
    simp only [compileFor, Prog.quote, price, ih, zero, tick_join, Nat.max_zero,
      Usage.tick_seq, Usage.times_tick, Nat.add_zero, compute, Bound.eval, Bound.eval_plus]
    rw [Nat.add_comm l.setup]
  | inlineCall c body ih =>
    simp only [compileFor, Prog.quote, price, ih, Usage.tick_seq, Nat.add_zero, compute,
      Bound.eval_plus, Bound.eval, Bool.false_eq_true, ite_false]
  | partition q =>
    simp only [compileFor, Prog.quote, price, Usage.times_tick, Usage.tick_seq, compute, Bound.eval]
    rw [Nat.add_comm 1, Nat.add_assoc]

/-- Specializing probe counts only decreases the core quote. Unlike
state equivalence, this inequality needs no lower bound on the sizes. -/
theorem quoteFor_le (p : Block) (len n : Nat) (sizes : Input → Nat)
    (le : ∀ src, sizes src ≤ n) :
    ((p.compileFor len sizes).quote price).Le ((p.compile len n).quote price) := by
  induction p generalizing sizes with
  | skip | act => exact .refl _
  | seq a b ha hb =>
    exact Usage.seq_mono (ha sizes le)
      (Usage.seq_mono (.refl _) (Usage.join_mono (hb sizes le) (.refl _)))
  | branch _ a b ha hb =>
    exact Usage.seq_mono (.refl _) (Usage.join_mono (ha sizes le) (hb sizes le))
  | inlineCall c b ih =>
    exact Usage.seq_mono (.refl _)
      (Usage.seq_mono (ih (fun src => sizes (c.source src)) (fun _ => le _)) (.refl _))
  | loop l b ih =>
    have visit := Usage.seq_mono (.refl (Usage.tick 1)) (Usage.join_mono
      (Usage.seq_mono (ih sizes le) (.refl .zero)) (.refl .zero))
    refine Usage.seq_mono (.refl _) (Usage.seq_mono ((Usage.times_mono visit _).trans ?_) (.refl _))
    let upper := (Usage.tick 1).seq ((((b.compile len n).quote price).seq .zero).join .zero)
    change (upper.times (l.limit.eval (sizes l.src))).Le (upper.times (l.limit.eval n))
    have zero : Usage.zero = Usage.tick 0 := rfl
    simp only [upper, b.quote, zero, tick_join, Nat.max_zero, Usage.tick_seq, Usage.times_tick]
    exact Usage.tick_mono (Nat.mul_le_mul_left _ (l.limit.mono (le _)))
  | partition q =>
    refine Usage.seq_mono (.refl _) (Usage.seq_mono ?_ (.refl _))
    change ((Usage.tick q.cost).times (bits (sizes q.src))).Le ((Usage.tick q.cost).times (bits n))
    rw [Usage.times_tick, Usage.times_tick]
    exact Usage.tick_mono (Nat.mul_le_mul_left _ (bits_mono (le _)))

theorem sound (p : Block) {len : Nat} (n : Nat) (s : State len) (space : Nat) :
    ((p.compile len n).run sem s space).2.Le (Usage.tick (p.bound.eval n)) := by
  rw [← p.quote len n]
  exact Prog.quote_sound priced _ _ _

end Block

structure Func where
  name : String
  target : String
  readers : List String
  params : List String
  returnsWord : Bool
  body : Block
  checked : body.indexOK [] = true
  quote : Quote body.bound
  readOnly : Bool
  effect : readOnly = true → body.readOnly = true
  deriving Repr

def limit (buf : List Word) (readers : List (List Word)) : Nat :=
  readers.foldl (fun n xs => max n xs.length) buf.length

namespace Func

def cost (f : Func) (n : Nat) : Nat := f.quote.bill.eval n

def formula (f : Func) : String := toString f.quote.bill

theorem mono (f : Func) {n m : Nat} (h : n ≤ m) : f.cost n ≤ f.cost m := f.quote.bill.mono h

def initial (f : Func) (buf : List Word) (readers : List (List Word)) (args : List Word) :
    State buf.length :=
  let inputs := f.readers.zip (readers.map fun xs => xs.toArray.toSubarray)
  let scope := Scope.start f.target buf.length inputs f.params args
  ⟨scope, ⟨buf.toArray, List.size_toArray⟩⟩

/-- Only the initial lengths determine the schedule. Every branch,
focused writeback and loop iteration still runs through the core. -/
def execute (f : Func) (buf : List Word) (readers : List (List Word)) (args : List Word) :
    State buf.length × Usage :=
  let s := f.initial buf readers args
  (f.body.compileFor buf.length s.size).run sem s 0

def run (f : Func) (buf : List Word) (readers : List (List Word)) (args : List Word) :
    List Word × Word :=
  let s := (f.execute buf readers args).1
  (s.data.toList, s.result)

theorem length (f : Func) (buf readers args) :
    (f.run buf readers args).1.length = buf.length := Vector.length_toList

private theorem reader_bound (readers : List (List Scalar.Word)) (start : Nat) :
    let n := readers.foldl (fun i xs => max i xs.length) start
    start ≤ n ∧ ∀ xs ∈ readers, xs.length ≤ n := by
  induction readers generalizing start with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := ih (max start x.length)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) head, fun ys mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_trans (Nat.le_max_right ..) head
    · exact tail _ rest

theorem initial_size (f : Func) (buf readers args) (src : Input) :
    (f.initial buf readers args).size src ≤ limit buf readers := by
  have bound := reader_bound readers buf.length
  cases src with
  | target => exact bound.1
  | reader i =>
    let arrays := (f.readers.zip (readers.map fun xs => xs.toArray.toSubarray)).map Prod.snd
    change (arrays[i]?.getD #[].toSubarray).size ≤ _
    cases h : arrays[i]? with
    | none => exact Nat.zero_le _
    | some a =>
      obtain ⟨⟨_,xs⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
      simpa [limit, Subarray.size_eq, Array.toSubarray, Subarray.stop, Subarray.start]
        using bound.2 ys hys

theorem sound (f : Func) (buf readers args) :
    (f.execute buf readers args).2.Le (Usage.tick (f.cost (limit buf readers))) := by
  have upper := f.body.quoteFor_le buf.length _ _ (f.initial_size buf readers args)
  rw [f.body.quote] at upper
  exact (Prog.quote_sound priced _ _ _).trans (upper.trans (Usage.tick_mono (f.quote.valid _)))

end Func

def fits (f : Func) (b : Bound) : Bool := f.quote.bill.fits b

theorem fits_sound {f : Func} {b : Bound} (h : fits f b = true) (n : Nat) :
    f.cost n ≤ b.eval n := Bound.fits_sound h n

end Lorenz.Loan
