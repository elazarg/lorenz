import Proofs.Batch
import Proofs.AllowanceFast

/-!
# Swapping a compiled policy in a running worker

The decoder and the owner receive unchanged grants. The policy may
be paid fewer steps. Only payloads that reach its entry point need
funding. Equality covers lookup order, interruptions, storage refusals
and the external offer.
-/
namespace Lorenz.Library.Batch.Swap
open Plugin Scalar
open BatchPrefix (stageWords staged)

def query (r : BatchPrefix.Request) (m : BatchPrefix.Stale) (fuel : Word) (xs : List Word) :=
  if xs.length ≤ 512 then
    Allowance.Fast.invoke xs r.control fuel r.policy.cells r.policy.frames
      r.next (stageWords xs m.words) r.lookup (fun _ _ => .accept)
  else none

def run (r : Request) (m : MemoryState) (fuel : Word) : Receipt :=
  finish r m (BatchPrefix.runWith r.input m.input (query r.input m.input fuel))

def Reaches (r : Request) (m : MemoryState) (xs : List Word) : Prop :=
  (BatchPrefix.run r.input m.input).decoded = some xs ∧ xs.length ≤ 512

theorem replacement (r : Request) (m : MemoryState) (fuel : Word)
    (paid : ∀ xs, Reaches r m xs → Allowance.Funded xs.length r.input.policy.budget ∧
      Allowance.Fast.Funded xs.length (allowance fuel r.input.policy.cells r.input.policy.frames)) :
    run r m fuel = Batch.run r m := by
  apply congrArg (finish r m)
  dsimp only [BatchPrefix.run,BatchPrefix.runWith]
  cases h : (BatchPrefix.unpack r.input m.input).bind BatchPrefix.receive with
  | none => simp only [Option.bind_none]
  | some xs =>
    simp only [Option.bind_some,query,BatchPrefix.query]
    by_cases small : xs.length ≤ 512
    · obtain ⟨before,after⟩ := paid xs ⟨h,small⟩
      rw [ite_eq_left small,ite_eq_left small,
        Allowance.Fast.replacement xs r.input.control r.input.policy.steps r.input.policy.cells
          r.input.policy.frames r.input.next (stageWords xs m.input.words) r.input.lookup
          (fun _ _ => .accept) _ fuel before after (staged xs m.input.words) (staged xs m.input.words)]
    · simp only [ite_eq_right small]

theorem preserves (r : Request) (m : MemoryState)
    (paid : ∀ xs, Reaches r m xs → Allowance.Funded xs.length r.input.policy.budget) :
    run r m r.input.policy.steps = Batch.run r m :=
  replacement r m _ fun xs reach =>
    ⟨paid xs reach, Allowance.Fast.preserves (paid xs reach)⟩

end Lorenz.Library.Batch.Swap
