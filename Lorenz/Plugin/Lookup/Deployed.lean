import Lorenz.Plugin.Lookup.Bound
import Lorenz.Plugin.Lookup.Correct
import Lorenz.Plugin.Lookup.Credit
import Lorenz.Plugin.Pipeline.Search

/-! Combine submitted bytes, the record scan and both guest ceilings.
A denied invocation needs no initialized inputs. An interrupted host
call returns an interrupted receipt with its credit already spent. -/
namespace Lorenz.Plugin.Lookup
open Wasm (Cost Word)
open Lorenz.Stream (Readers)

/-- The checked wrapper receives only memory, the ABI arguments and
the host. The logical list of authorized requests is a consequence. -/
def invoke (s : Spec) (ports : Ports) (m : Pipeline.Image) (bytes : ByteArray)
    (mem : Memory.Words) (lens : List Word) (steps cells frames calls : Word)
    (args : List Word) (lookup : Host) (host : Delivery.Host) (mask : Pipeline.Watch := []) :
    Option Receipt × Cost :=
  match Pipeline.readLookup ports s m bytes with
  | .ok () => dispatch s ports m (Memory.fromWords mem lens steps cells frames calls args)
      lookup host mask
  | .error _ => (none,Memory.zero)

variable {s : Spec} {ports : Ports} {c : Pipeline} {bytes : ByteArray}

theorem complete_le (s : Spec) (ports : Ports) (a : Pipeline.Prepared c)
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (lookup : Host) (host : Delivery.Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    let fee := tally s lookup a.image rs args steps cells frames calls
    let r := run s ports c rs args (allowance steps cells frames) calls.toNat lookup host
    (complete fee r).Le (s.meter ports (a.boundAt (sizes rs) priced)) := by
  have h := tally_le s lookup a rs args steps cells frames calls len count arity priced agree
  have extra := extraOps_le s ports c rs args (allowance steps cells frames) calls.toNat lookup host
  exact ⟨Nat.le_trans (Nat.add_le_add h.1 extra) (Nat.le_of_eq (Nat.add_assoc ..)),h.2⟩

/-- Both per-request bounds count only complete records fitting the
quoted handoff. The deployment itself still accepts every valid length. -/
theorem request (s : Spec) (ports : Ports) (a : Pipeline.Prepared c)
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (lookup : Host) (host : Delivery.Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    let fee := tally s lookup a.image rs args steps cells frames calls
    let r := run s ports c rs args (allowance steps cells frames) calls.toNat lookup host
    let edge := s.forRequest c (sizes rs) priced
    (complete fee r).Le (edge.meter ports (a.boundAt (sizes rs) priced)) ∧
      r.spent ≤ edge.calls ports := by
  have h := tally_le_at s lookup a rs args steps cells frames calls len count arity priced agree
  have extra := extraOps_le s ports c rs args (allowance steps cells frames) calls.toNat lookup host
  exact ⟨⟨Nat.le_trans (Nat.add_le_add h.1 extra) (Nat.le_of_eq (Nat.add_assoc ..)),h.2⟩,
    spent_le_at s ports c rs args _ _ lookup host priced agree⟩

private theorem stages (a : Pipeline.Certificate c bytes ports (some s)) :
    ∃ e t, c = .more e t := by
  cases c with
  | more e t => exact ⟨e,t,rfl⟩
  | last e =>
    have bad := a.parsedLookup
    have route : ∃ x, a.image.route = .last x := by
      unfold Pipeline.Prepared.image
      cases a.code
      exact ⟨_,rfl⟩
    obtain ⟨x,h⟩ := route
    simp [Pipeline.readLookup,h] at bad

theorem deployed (a : Pipeline.Certificate c bytes ports (some s))
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (mem : Memory.Words) (lookup : Host) (host : Delivery.Host)
    (loaded : c.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    let receipt := run s ports c rs args (allowance steps cells frames) calls.toNat lookup host
    let fee := complete (tally s lookup a.image rs args steps cells frames calls) receipt
    let cap := s.meter ports (a.boundAt (sizes rs) priced)
    let go := fun mask => invoke s ports a.image bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args lookup host mask
    go [] = (some receipt,fee) ∧ go (watch s lookup calls c a.image rs args) = (some receipt,fee) ∧
      fee.Le cap ∧ cap.Le a.bill.toCost ∧ receipt.spent ≤ calls.toNat ∧ receipt.spent ≤ s.calls ports := by
  obtain ⟨e,t,rfl⟩ := stages a
  have path := dispatch_eq s ports a.toPrepared rs args steps cells frames calls mem lookup host
  simp only [invoke,a.parsedLookup,Memory.fromWords_start]
  exact ⟨path [] len count arity loaded (fun _ => Pipeline.unrestricted _),
    path _ len count arity loaded (fun _ => Pipeline.restricted _),
    complete_le s ports a.toPrepared rs args steps cells frames calls lookup host len count arity priced agree,
    s.meter_mono ports (a.boundAt_le _ _), spent_le_calls .., spent_le_count ..⟩

/-- An operation limit can select a different lowering. Replaying the
chosen implementation proves that it stays within the requested limit. -/
theorem covers {req ns k priced}
    (a : Pipeline.Selection c req ns (some k) priced ports (some s))
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (lookup : Host) (host : Delivery.Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (shape : sizes rs = ns) (agree : priced = [] ∨ priced = args) :
    let fee := tally s lookup a.checked.image rs args steps cells frames calls
    let r := run s ports c rs args (allowance steps cells frames) calls.toNat lookup host
    (complete fee r).ops ≤ k := by
  subst ns
  exact Nat.le_trans (request s ports a.checked.toPrepared rs args steps cells frames calls
    lookup host len count arity priced agree).1.1 a.request

end Lorenz.Plugin.Lookup
