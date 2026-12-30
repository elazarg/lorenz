import Lorenz.Resource

/-!
# Scratch released after the last reader

A pass allocates its destination while its predecessor's output is
still available. Once it returns, that older buffer can be released.
The first width and the peak suffice to compose a suffix with a new
pass. The signed transfer below accounts for the release explicitly.
-/
namespace Lorenz.Plugin.Pipeline

structure Scratch where
  first : Nat
  peak : Nat
  fit : first ≤ peak
  deriving Repr, DecidableEq

namespace Scratch

def single (width : Nat) : Scratch := ⟨width,width,Nat.le_refl _⟩

def prepend (width : Nat) (rest : Scratch) : Scratch :=
  ⟨width,max (width + rest.first) rest.peak,
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_max_left ..)⟩

variable (s : Scratch)

/-- The caller has already paid for the preceding buffer. It is
returned at the end of the first pass in this suffix. -/
def need (previous : Nat) : Demand :=
  ⟨max s.first (s.peak - previous), -(previous : Int)⟩

theorem need_zero : s.need 0 = .ofGate s.peak s.peak := by
  simp [need,Demand.ofGate,Nat.max_eq_right s.fit]

theorem need_single (w prev : Nat) :
    (single w).need prev = .ofGate w (w+prev) := by
  simp only [need,single,Demand.ofGate,Demand.mk.injEq]
  omega

/-- Acquire w words, release the preceding buffer, then run the suffix
with w words already held. -/
theorem need_prepend (w prev : Nat) :
    (prepend w s).need prev = (Demand.ofGate w prev).seq (s.need w) := by
  simp only [need,prepend,Demand.ofGate,Demand.seq,Demand.mk.injEq]
  omega

theorem two (w u : Nat) : (prepend w (single u)).peak = w + u :=
  Nat.max_eq_left (Nat.le_add_left ..)

def Le (a b : Scratch) := a.first ≤ b.first ∧ a.peak ≤ b.peak

theorem Le.trans {a b c : Scratch} (h : a.Le b) (g : b.Le c) : a.Le c :=
  ⟨Nat.le_trans h.1 g.1,Nat.le_trans h.2 g.2⟩

theorem single_mono {m n : Nat} (h : m ≤ n) : (single m).Le (single n) := ⟨h,h⟩

theorem prepend_mono {m n : Nat} {a b : Scratch} (h : m ≤ n) (g : a.Le b) :
    (prepend m a).Le (prepend n b) :=
  ⟨h,Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add h g.1) (Nat.le_max_left ..),
    Nat.le_trans g.2 (Nat.le_max_right ..)⟩⟩

end Scratch
end Lorenz.Plugin.Pipeline
