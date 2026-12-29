import Lorenz.Residual

/-!
# Data availability and deadlines

A clock maps an arbitrary start time to an earliest finish time. For
fixed delays, absolute release times and waits for multiple inputs,
this is exactly `max floor (start + delay)`. Existing demand summaries
represent these clocks. A chronological sequence composes the demands
in reverse order. Neither this model nor the source step budget assigns
any physical duration to a Lorenz instruction.
-/

namespace Lorenz.Timing

structure Clock where
  demand : Demand
  valid : demand.Valid
  forward : 0 ≤ demand.net

namespace Clock

def run (c : Clock) (start : Nat) := c.demand.required start

/-- Elapsed ticks counted from the moment the input is ready. -/
def delay (n : Nat) : Clock :=
  ⟨.ofGate n 0, Demand.valid_ofGate .., by simp [Demand.ofGate]⟩

/-- Wait until an absolute time. Inputs arriving later pass immediately. -/
def release (n : Nat) : Clock :=
  ⟨.ofGate n n, Demand.valid_ofGate .., by simp [Demand.ofGate]⟩

def seq (a b : Clock) : Clock :=
  ⟨b.demand.seq a.demand,b.valid.seq a.valid,Int.add_nonneg b.forward a.forward⟩

/-- The two paths begin from the same input time. A wait for both
releases its result at the later of the two times. -/
def both (a b : Clock) : Clock :=
  ⟨a.demand.join b.demand,a.valid.join b.valid,
    Int.le_trans a.forward (Int.le_max_left ..)⟩

theorem run_eq (c : Clock) (s : Nat) :
    c.run s = max c.demand.peak (s + c.demand.net.toNat) := by
  have := c.forward
  simp only [run,Demand.required,Demand.seq,Demand.ofGate]
  omega

@[simp] theorem run_delay (n s : Nat) : (delay n).run s = s+n := by
  simp [run_eq,delay,Demand.ofGate]

@[simp] theorem run_release (n s : Nat) : (release n).run s = max n s := by
  simp [run_eq,release,Demand.ofGate]

@[simp] theorem run_seq (a b : Clock) (s : Nat) : (a.seq b).run s = b.run (a.run s) :=
  Demand.required_seq b.demand a.demand s

@[simp] theorem run_both (a b : Clock) (s : Nat) :
    (a.both b).run s = max (a.run s) (b.run s) :=
  Demand.required_join a.demand b.demand s

theorem no_earlier (c : Clock) (s : Nat) : s ≤ c.run s := by
  rw [run_eq]
  omega

/-- A deadline before the floor is impossible, even at time zero. -/
def latest (c : Clock) (deadline : Nat) : Option Nat :=
  if c.demand.peak ≤ deadline then some (c.demand.remaining deadline) else none

theorem meets (c : Clock) (start deadline : Nat) :
    c.run start ≤ deadline ↔ ∃ last, c.latest deadline = some last ∧ start ≤ last := by
  rw [run, Demand.required_iff c.valid]
  unfold latest
  split <;> simp_all <;> omega

theorem impossible (c : Clock) (deadline : Nat) :
    c.latest deadline = none ↔ ∀ s, deadline < c.run s := by
  simp only [← Nat.not_le,meets]
  cases c.latest deadline <;> simp
  exact ⟨0,Nat.zero_le _⟩

/-- Check a replacement for all start times using one boundary case.
Each summary here describes a fixed timing policy. -/
theorem dominates_iff (a b : Clock) :
    (∀ s, a.run s ≤ b.run s) ↔ a.run (b.demand.remaining b.demand.peak) ≤ b.demand.peak :=
  (Demand.le_iff_required a.valid b.valid).symm.trans
    (Demand.le_iff_boundary a.valid b.valid)

end Clock

/-- One-dimensional sites. Logical address values do not determine
locations. A placement assigns them separately. -/
def distance (x y : Nat) := (x-y) + (y-x)

theorem distance_symm (x y : Nat) : distance x y = distance y x := Nat.add_comm ..

theorem distance_triangle (x y z : Nat) : distance x z ≤ distance x y + distance y z := by
  unfold distance
  omega

/-- The request travels out, receives fixed service and travels back.
A profile chooses ticks per hop and service ticks per request. -/
structure Line where
  core : Nat
  perHop : Nat
  service : Nat
  deriving Repr

def Line.fetch (m : Line) (home : Nat) : Clock :=
  let trip := Clock.delay (m.perHop * distance m.core home)
  (trip.seq (.delay m.service)).seq trip

theorem Line.fetch_time (m : Line) (home start : Nat) :
    (m.fetch home).run start =
      start + (2 * (m.perHop * distance m.core home) + m.service) := by
  simp only [fetch,Clock.run_seq,Clock.run_delay]
  omega

end Lorenz.Timing
