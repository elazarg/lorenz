import Proofs.OwnedFramePass

/-! Isolate the two attempts in the actual checked procedure. A stream call
first measures the output, then asks for its exact length and only writes
on admission. A successful call returns a word along with the owner. -/
namespace Lorenz.Library.OwnedFrame.Path
open Store

abbrev Outcome (α : Type) := Sum (Word × Buffer × α) (Buffer × α)

def distribute (r : Sum Pending Buffer) (v : α) : Sum (Pending × α) (Buffer × α) :=
  r.elim (fun p => .inl (p,v)) (fun old => .inr (old,v))

private def reserve (f : Stream.Func) (read : α → Stream.Readers)
    (b : Buffer) (len : Word) (payload : α) (s : Nat) : Outcome α × Usage :=
  let r := sem (.request 4096) (b, len) s
  let writePass : Outcome α × Usage := (distribute r.1 payload).elim
    (fun arg =>
      let data := f.run (read arg.2) []
      let u := Usage.tick (f.pass (read arg.2) []).2.steps.peak
      let dst := write arg.1 fun i => data.1.toArray[i]?.getD 0
      (.inl (data.2, dst, arg.2), (Usage.zero.seq (u.seq .zero)).seq .zero))
    (fun old => (.inr old, .zero))
  (writePass.1, r.2.seq (.seq .zero writePass.2))

def plan (f : Stream.Func) (read : α → Stream.Readers) (b : Buffer) (payload : α) :
    Sum ((Buffer × Word) × α) (Buffer × α) × Usage :=
  let m := (f.run (read payload) []).1.length
  let u := Usage.zero.seq (.tick (f.pass (read payload) []).2.steps.peak)
  (if m ≤ 4096 ∧ m < 2^32 then .inl ((b, BitVec.ofNat 32 m), payload) else .inr (b,payload), u)

def attempt (f : Stream.Func) (read : α → Stream.Readers)
    (b : Buffer) (payload : α) (s : Nat) : Outcome α × Usage :=
  let p := plan f read b payload
  let out := p.1.elim
    (fun pack => reserve f read pack.1.1 pack.1.2 pack.2 (p.2.cells.remaining s))
    (fun old => (.inr old, .zero))
  (out.1, (p.2.seq out.2).invoke)

abbrev Payload := Buffer × Buffer × Unit
abbrev Counted := Saved × Payload
abbrev Reply := (Sum Buffer Buffer × Unit) × Usage

def first (x : Buffer) (s : Nat) : Sum Counted Counted × Usage :=
  let t := attempt Frames.encoder.provider (fun v : Word × Saved × Buffer × Unit =>
    [v.2.2.1.data]) .empty (0,⟨0⟩,x,()) s
  let choice : Sum Counted Counted × Usage := t.1.elim
    (fun y => (.inl (⟨y.1⟩,y.2.1,y.2.2.2.2), .tick 1))
    (fun y => (.inr (y.2.2.1,y.1,y.2.2.2), .zero))
  (choice.1, Usage.zero.seq (t.2.seq choice.2))

def second (x : Payload) (s : Nat) : Sum Payload Payload × Usage :=
  let t := attempt Frames.encoder.provider (fun v : Word × Buffer × Unit =>
    [v.2.1.data]) x.1 (BitVec.ofNat 32 x.1.spare,x.2) s
  let choice : Sum Payload Payload × Usage := t.1.elim
    (fun y => (.inl (y.2.1,y.2.2.2), .zero))
    (fun y => (.inr (y.1,y.2.2), .zero))
  (choice.1, Usage.zero.seq (t.2.seq choice.2))

private def dropCost (x : Buffer) := Usage.zero.seq ((release x.cells).seq .zero)

private def success (before : Usage) (x : Payload) : Reply :=
  ((.inl x.1, ()), ((before.seq (dropCost x.2.1)).seq Usage.zero.invoke).seq .zero)

private def retry (x : Counted) (s : Nat) : Reply :=
  let r := second x.2 ((release 1).cells.remaining s)
  let done := r.1.elim (success .zero)
    (fun y => ((.inr y.2.1,()), (Usage.zero.seq (dropCost y.1)).seq .zero))
  (done.1, (release 1).seq (r.2.seq done.2))

def setup : Usage := ⟨.ofGate 3 0, .ofGate 2 0, .zero⟩

def path (x : Buffer) (free : Nat) : Reply :=
  let s := setup.cells.remaining free
  let r := first x s
  let done := r.1.elim (fun y => success (release 1) y.2)
    (fun y => retry y (r.2.cells.remaining s))
  (done.1, (setup.seq (r.2.seq done.2)).invoke)

/- Kernel equality with the resolved code, before erasing any sequencing
of zero-cost permutations or simplifying the usage algebra. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem checked : ∀ (x : Buffer) (free : Nat),
    program.run sem (x,()) free = path x free := by kernel_rfl

/-- One plan reads the payload. A successful reservation then pays for
the output words and the same pass again. -/
def planned (q : Nat) : Usage := ⟨.ofGate (q+1) 0, .zero, ⟨1,0⟩⟩
def refused (q m : Nat) : Usage := ⟨.ofGate (q+m+3) m, .zero, ⟨1,0⟩⟩
def emitted (q m : Nat) : Usage := ⟨.ofGate (2*q+m+3) 0, .ofGate m 0, ⟨1,0⟩⟩

private theorem charge_ready (q m : Nat) :
    ((Usage.tick q).seq ((⟨.ofGate (2+m) 0, .ofGate m 0, .zero⟩ : Usage).seq
      (.tick q))).invoke = emitted q m := by
  simp [Usage.tick, Usage.seq, Usage.invoke, Demand.ofGate, Demand.zero, Demand.seq,
    emitted] <;> omega

private theorem charge_refused (q m : Nat) :
    ((Usage.tick q).seq ⟨.ofGate (2+m) m, .zero, .zero⟩).invoke = refused q m := by
  simp [Usage.tick, Usage.seq, Usage.invoke, Demand.ofGate, Demand.zero, Demand.seq,
    refused] <;> omega

private theorem charge_planned (q : Nat) : (Usage.tick q).invoke = planned q := by
  simp [Usage.tick, Usage.invoke, Demand.ofGate, Demand.zero, Demand.seq, planned] <;> omega

def ticket (m : Nat) : Pending := ⟨⟨[],m, Nat.zero_le _⟩,m,by simp⟩

private theorem written (xs : List Word) :
    write (ticket xs.length) (fun i => xs.toArray[i]?.getD 0) = Buffer.ofList xs := by
  have same : (List.range xs.length).map (fun i => xs.toArray[i]?.getD 0) = xs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getElem?_eq_getElem hi]
  simp only [write, ticket, same, List.nil_append, Buffer.ofList]

theorem reserve_eq (m s : Nat) (pos : 0 < m) (fits : m ≤ 4096) :
    sem (.request 4096) (Buffer.empty,BitVec.ofNat 32 m) s =
    if m ≤ s then
      (.inl (ticket m), ⟨.ofGate (2+m) 0, .ofGate m 0, .zero⟩)
    else (.inr .empty, ⟨.ofGate (2+m) m, .zero, .zero⟩) := by
  rw [sem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left fits]
  by_cases room : m ≤ s <;>
    simp [Buffer.empty, Buffer.ofList, Buffer.reserveUsage, Buffer.reserve, ticket,
      room, Nat.not_le.mpr pos]

theorem pass_result (xs : List Word) :
    Frames.encoder.provider.run [xs] [] = (Frames.frame xs, BitVec.ofNat 32 xs.length) :=
  Frames.encode_eq xs

def steps (xs : List Word) := 9 + 8*xs.length + 2*xs.count 0

theorem attempt_eq (read : α → Stream.Readers) (x : α) (s : Nat) (xs : List Word)
    (h : read x = [xs]) :
    attempt Frames.encoder.provider read .empty x s =
    let q := steps xs
    let m := (Frames.frame xs).length
    if 4096 < m then (.inr (.empty,x), planned q)
    else if m ≤ s then
      (.inl (BitVec.ofNat 32 xs.length, .ofList (Frames.frame xs),x), emitted q m)
    else (.inr (.empty,x), refused q m) := by
  let m := (Frames.frame xs).length
  have tick : (Frames.encoder.provider.pass [xs] []).2.steps.peak = steps xs := by
    rw [pass_price]; rfl
  have keep : (Usage.tick (steps xs)).cells.remaining s = s := by
    simp [Usage.tick, Demand.remaining, Demand.zero]
  by_cases large : 4096 < m
  · have no : ¬(m ≤ 4096 ∧ m < 2^32) := by omega
    simp only [attempt, plan, h, pass_result, tick, m, Usage.zero_seq, large, no, ite_false,
      Sum.elim_inr, Usage.seq_zero (Usage.valid_tick _), charge_planned, ite_true]
  · have fits : m ≤ 4096 := by omega
    have pos : 0 < m := by unfold m; rw [Frames.wire_length]; omega
    have inside : m ≤ 4096 ∧ m < 2^32 := by omega
    simp only [attempt, plan, h, pass_result, tick, Usage.zero_seq, m, ite_eq_left inside, ite_eq_right large,
      Sum.elim_inl, keep, reserve, reserve_eq m s pos fits]
    by_cases room : (Frames.frame xs).length ≤ s <;>
      simp only [room, ite_true, ite_false, distribute, Sum.elim_inl, Sum.elim_inr,
        Usage.seq_zero (Usage.valid_tick _), h, tick, pass_result, written]
    · rw [charge_ready]
    · have valid : (⟨.ofGate (2+m) m,.zero,.zero⟩ : Usage).Valid := by simp [Usage.Valid]
      rw [Usage.seq_zero valid, charge_refused]

private theorem planned_valid (q : Nat) : (planned q).Valid := by
  simp [Usage.Valid, planned, Demand.Valid, Demand.zero, Demand.ofGate]

private theorem refused_valid (q m : Nat) : (refused q m).Valid := by
  simp [Usage.Valid, refused, Demand.Valid, Demand.zero, Demand.ofGate] <;> omega

private theorem emitted_valid (q m : Nat) : (emitted q m).Valid := by
  simp [Usage.Valid, emitted, Demand.Valid, Demand.ofGate]

theorem first_eq (xs : List Word) (s : Nat) :
    first (.ofList xs) s =
    let q := steps xs
    let m := (Frames.frame xs).length
    let before : Counted := (⟨0⟩,.empty,.ofList xs,())
    let after : Counted := (⟨BitVec.ofNat 32 xs.length⟩,.ofList (Frames.frame xs),.ofList xs,())
    if 4096 < m then (.inr before, planned q)
    else if m ≤ s then (.inl after, (emitted q m).seq (.tick 1))
    else (.inr before, refused q m) := by
  unfold first
  rw [attempt_eq _ _ _ xs] <;> try rfl
  dsimp only
  split <;> (try split) <;> simp [planned_valid, refused_valid]

theorem second_eq (xs : List Word) (s : Nat) :
    second (.empty,.ofList xs,()) s =
    let q := steps xs
    let m := (Frames.frame xs).length
    let before : Payload := (.empty,.ofList xs,())
    let after : Payload := (.ofList (Frames.frame xs),.ofList xs,())
    if 4096 < m then (.inr before, planned q)
    else if m ≤ s then (.inl after, emitted q m)
    else (.inr before, refused q m) := by
  unfold second
  rw [attempt_eq _ _ _ xs] <;> try rfl
  dsimp only
  split <;> (try split) <;> simp [planned_valid, refused_valid, emitted_valid]

private theorem drop_eq (x : Buffer) : dropCost x = release x.cells := by
  have ok : (release x.cells).Valid := by simp [Usage.Valid, release]
  simp [dropCost, ok]

def failed (u : Usage) : Usage :=
  (setup.seq (u.seq ((release 1).seq (u.seq (release 1))))).invoke

def direct (q m n : Nat) : Usage :=
  (setup.seq (((emitted q m).seq (.tick 1)).seq (((release 1).seq
    (release (n+1))).seq Usage.zero.invoke))).invoke

def rescued (q m n : Nat) : Usage :=
  (setup.seq ((refused q m).seq ((release 1).seq ((emitted q m).seq
    ((release (n+1)).seq Usage.zero.invoke))))).invoke

def cost (n z s : Nat) : Usage :=
  let q := 9 + 8*n + 2*z
  let m := n + z + 2
  if 4096 < m then failed (planned q)
  else if m + 2 ≤ s then direct q m n
  else if m + 1 ≤ s then rescued q m n
  else failed (refused q m)

theorem setup_remaining (s : Nat) : setup.cells.remaining s = s - 2 := by
  simp only [setup, Demand.remaining, Demand.ofGate]; omega

theorem refund (s : Nat) : (release 1).cells.remaining s = s + 1 := by
  simp only [release, Demand.remaining, Demand.ofGate]; omega

theorem planned_remaining (q s : Nat) : (planned q).cells.remaining s = s := by
  simp [planned, Demand.remaining, Demand.zero]

theorem refused_remaining (q m s : Nat) : (refused q m).cells.remaining s = s := by
  simp [refused, Demand.remaining, Demand.zero]

-- A frame always includes two terminator words. These tests remain valid
-- even on an unfunded path where subtraction of the setup cells saturates.
theorem first_room (n s : Nat) : n + 2 ≤ s - 2 ↔ n + 2 + 2 ≤ s := by omega
theorem retry_room (n s : Nat) : n + 2 ≤ s - 2 + 1 ↔ n + 2 + 1 ≤ s := by omega

theorem eval (xs : List Word) (s : Nat) :
    path (.ofList xs) s = ((result xs s,()), cost xs.length (xs.count 0) s) := by
  let m := xs.length + xs.count 0 + 2
  have ok (n : Nat) : (release n).Valid := by simp [Usage.Valid, release]
  have sent (n : Nat) := (ok n).seq Usage.valid_zero.invoke
  have done (n : Nat) := ((ok 1).seq (ok n)).seq Usage.valid_zero.invoke
  simp only [path, setup_remaining, first_eq, Frames.wire_length, steps, cost, result, first_room]
  split
  · rename_i over
    have no : ¬(m ≤ 4096 ∧ m + 1 ≤ s) := by omega
    simp only [m, ite_eq_right no, Sum.elim_inr, retry, second_eq, Frames.wire_length, steps,
      ite_eq_left over, planned_remaining, refund, drop_eq, Usage.zero_seq, Usage.seq_zero (ok _)]
    rfl
  · rename_i inside
    split
    · have yes : m ≤ 4096 ∧ m + 1 ≤ s := by omega
      simp only [m, ite_eq_left yes, Sum.elim_inl, success, drop_eq, Usage.seq_zero (done _),
        direct, Buffer.cells, Buffer.ofList, Nat.add_comm 1]
    · simp only [Sum.elim_inr, retry, refused_remaining, refund, second_eq, Frames.wire_length,
        steps, ite_eq_right inside, retry_room]
      split
      · have yes : m ≤ 4096 ∧ m + 1 ≤ s := by omega
        simp only [m, ite_eq_left yes, Sum.elim_inl, success, drop_eq, Usage.zero_seq,
          Usage.seq_zero (sent _), rescued, Buffer.cells, Buffer.ofList, Nat.add_comm 1]
      · have no : ¬(m ≤ 4096 ∧ m + 1 ≤ s) := by omega
        simp only [m, ite_eq_right no, Sum.elim_inr, drop_eq, Usage.zero_seq, Usage.seq_zero (ok _)]
        rfl

end Lorenz.Library.OwnedFrame.Path
