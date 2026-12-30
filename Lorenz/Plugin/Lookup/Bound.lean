import Lorenz.Plugin.Lookup.Tally
import Lorenz.Plugin.Pipeline.Bound

/-!
# The request ceiling across a lookup

Changing the fields can change the path through every consumer. The
pipeline's suffix budget covers all values up to the producer's output
length and any remaining call balance. The query loop has its own
ceiling, charged only once between the first two helpers.
-/
namespace Lorenz.Plugin.Lookup
open Wasm (Word Cost)
open Pipeline (Route)
open Lorenz.Stream (Readers)

private theorem reserve {a b extra : Cost} (h : a.Le b) : a.Le (appendCost extra b) := by
  simp only [Cost.Le,appendCost] at *
  omega

private theorem prepend {paid tail cap actual extra : Cost}
    (base : (appendCost paid tail).Le cap) (more : actual.Le (appendCost extra tail)) :
    (appendCost paid actual).Le (appendCost extra cap) := by
  simp only [Cost.Le,appendCost] at *
  omega

private theorem handoff_le (s : Spec) (lookup : Host) (xs : List Word) (tail : Route)
    (steps cells frames calls : Word) (rs : Readers) (args : List Word) {budget : Cost}
    {width : Nat} (bounded : xs.length ≤ width)
    (next : ∀ ys : List Word, ys.length ≤ xs.length → ∀ credit : Word,
      (tail.tally steps cells frames credit (ys :: rs) args).Le budget) :
    (handoff (fill s lookup xs calls.toNat) tail steps cells frames calls rs args).Le
      (appendCost (s.atWidth width).ceiling budget) := by
  have charge := charge_at s lookup calls.toNat bounded
  unfold handoff
  split
  · simp only [Cost.Le,appendCost] at *
    omega
  · rename_i ys done
    have rest := next ys (Nat.le_of_eq (fill_length done))
      (balance (fill s lookup xs calls.toNat) calls)
    simp only [Cost.Le,appendCost] at *
    omega

private theorem route_le (s : Spec) (lookup : Host) {r : Route}
    {steps cells frames calls : Word} {rs : Readers} {args : List Word} {cap : Cost}
    {width quote : Nat} (h : r.Bounded steps cells frames calls rs args width cap)
    (room : width ≤ quote) :
    (tallyRoute s lookup steps cells frames calls rs args r).Le
      (appendCost (s.atWidth quote).ceiling cap) := by
  cases r with
  | last => simp [tallyRoute,Memory.zero,Cost.Le]
  | more a tail =>
    obtain ⟨budget,whole,stop,bounded,next⟩ := h
    rw [tallyRoute]
    refine prepend whole ?_
    split
    · exact reserve stop
    · exact handoff_le s lookup _ tail steps cells frames calls _ _ (Nat.le_trans bounded room) next

variable (s : Spec) (lookup : Host) {c : Pipeline} (a : Pipeline.Prepared c)
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (priced : List Word) (agree : priced = [] ∨ priced = args)
include len count arity agree

/-- Only complete records that fit the producer's quoted width can be
queried. The same bound covers a malformed buffer or an earlier stop. -/
theorem tally_le_at :
    (tally s lookup a.image rs args steps cells frames calls).Le
      (appendCost (s.forRequest c (sizes rs) priced).ceiling (a.boundAt (sizes rs) priced)) := by
  have path := a.path_bound rs args steps cells frames calls len count arity priced agree
  dsimp only at path
  simp only [tally]
  split
  · rename_i hit
    rw [ite_eq_left hit] at path
    obtain ⟨_,route,cap⟩ := path
    exact prepend cap (route_le s lookup route (Nat.min_le_left ..))
  · rename_i miss
    rw [ite_eq_right miss] at path
    exact reserve path

/-- Widen the request quote to the declared record limit. -/
theorem tally_le :
    (tally s lookup a.image rs args steps cells frames calls).Le
      (appendCost s.ceiling (a.boundAt (sizes rs) priced)) := by
  refine (tally_le_at s lookup a rs args steps cells frames calls len count arity priced agree).trans ?_
  have h : (s.forRequest c (sizes rs) priced).ceiling.Le s.ceiling := s.atWidth_le _
  simp only [Cost.Le,appendCost] at h ⊢
  omega

end Lorenz.Plugin.Lookup
