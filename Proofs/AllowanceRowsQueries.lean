import Proofs.AllowanceRowsGate
import Lorenz.Plugin.Lookup.Guards

/-!
# The lookup sites in the record-oriented guest

Admission ends before the first private call. These checks resume only
at specific points in the decoded wrapper, with arbitrary producer and
lookup replies. Calls, loads, stores and loop transfers are boundaries.
The structured lookup model still owns their effects.
-/
namespace Lorenz.Library.Allowance.Records.Gate
open Wasm Plugin Lookup.Guards

/-- Function 0 publishes. Function 1 is the one-argument, two-result
lookup. The definition at index 2 is the six-argument wrapper. The
producer and consumer follow it in the function index space. -/
theorem exports :
    (Prefix.decodeWrapper bytes "run" 64).map (fun r =>
      (r.entry.imports,r.lookup,r.entry.arity,r.entry.locals,r.entry.pages,r.scratch,r.helpers)) =
    some (["publish"],some "limits",6,8,1,5120,[⟨6,2⟩,⟨5,1⟩]) := by kernel_rfl

def fragments := Prefix.segments bytes "run" 64 10

/-- Decode the whole interval up to the end of the query loop. The
instruction boundaries locate each guard independently of byte offsets.
The load and store both use the producer's scratch base of 512 words. -/
theorem sites :
    fragments = some (interval spec [0,1,2,3,4,5] 3 6 1 512) := by kernel_rfl

/-- At producer return, reject a bad flag or an invalid handoff before
entering the loop. A successful handoff saves the length and resets
the cursor. The maximum is 256 records of three words each. -/
theorem checkLength (w : Env) (flag n : Word) :
    Prefix.runAt fragments 1 w [n,flag] =
      if flag = 0 then some (.returned 1,⟨5,1,1⟩)
      else if n.toNat % 3 = 0 ∧ n.toNat / 3 ≤ 256 then
        some (.next (store (store w 6 n) 0 0) [],⟨15,3,1⟩)
      else some (.returned 1,⟨15,3,1⟩) := by
  rw [sites]
  exact handoff_run spec 6 w flag n

/-- Every iteration reaching the debit either returns status 2 before
the key load or supplies both field addresses with one credit spent.
The key field is 0 and the destination field is 2. -/
theorem checkCredit (w : Env) :
    Prefix.runAt fragments 4 w [] =
      if w 4 = 0 then some (.returned 2,⟨5,1,1⟩)
      else some (.next (store w 4 (w 4 - 1)) [address (w 0) 0,address (w 0) 2],
        ⟨17,3,1⟩) := by
  rw [sites]
  exact visit_run spec w

/-- The host may supply any presence flag. Zero returns status 5 before
a store. The local credit balance is unchanged on the successful path. -/
theorem checkPresence (w : Env) (present value dest : Word) :
    Prefix.runAt fragments 6 w [present,value,dest] =
      if present = 0 then some (.returned 5,⟨4,3,1⟩)
      else some (.next w [value,dest],⟨2,3,1⟩) := by
  rw [sites]
  exact response_run w present value dest

end Lorenz.Library.Allowance.Records.Gate
