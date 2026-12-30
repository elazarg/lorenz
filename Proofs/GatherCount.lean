import Proofs.Gather

/-!
# Ordered gather with a returned miss count

The library appends every successful lookup. Its caller can require
a zero count for publication whenever the request length fits a word.
-/
namespace Lorenz.Library.GatherCount
open Named Lorenz.Stream Lorenz.Stream.Fold Scalar

def source := include_str "../lib/gather.lorlib"

def gather : StreamExport source ⟨"gather", 2, 0, true⟩ where
  found := by decide +kernel
  matchesSig := by decide +kernel

def misses (table keys : List Word) : Nat :=
  keys.countP fun i => table[i.toNat]?.isNone

private def visit : Block :=
  .seq .skip (.branch (.probe 0 (.var "i") "x")
    (.seq .skip (.step (.emit (.var "x"))))
    (.seq .skip (.step (.assign "misses" (.bin .add (.var "misses") (.lit 1))))))

private def body : Block :=
  .seq (.seq (.seq .skip (.step (.assign "misses" (.lit 0)))) (.scan (.each 1 "i") visit))
    (.step (.assign "$result" (.var "misses")))

private theorem checked : gather.provider.body = body := by kernel_rfl

private def step (table : List Word) (s : Registers) (i : Word) : Registers :=
  match table[i.toNat]? with
  | some v => (s.1, v :: s.2)
  | none => (s.1 + 1, s.2)

private theorem visit_step (table keys : List Word) :
    Fold.Implements [table,keys] "i" visit (register "misses") (step table) := by
  intro f i k
  cases hit : table[i.toNat]? <;>
    simp [visit, Block.code, Block.exits, guardRunning, Prog.run, Prog.thenRun,
      sem, Test.choose, readAt, Act.apply, Expr.eval, Expr.run, Bin.eval, observe, register,
      Frame.env_write, env_mk, output_push, output_write, cursors_write, step, hit]

private theorem collect (table keys : List Word) (s : Registers) :
    keys.foldl (step table) s =
      (s.1 + BitVec.ofNat 32 (misses table keys), (Gather.values table keys).reverse ++ s.2) := by
  induction keys generalizing s with
  | nil => simp [misses, Gather.values]
  | cons i keys ih =>
    rw [List.foldl_cons, ih]
    cases hit : table[i.toNat]? <;>
      simp [step, Gather.values, misses, hit, Nat.add_comm _ 1,
        BitVec.ofNat_add, BitVec.add_assoc]

private def finish (s : Registers) := (s.2.reverse, s.1)

theorem run (table keys : List Word) :
    gather.provider.run [table,keys] [] =
      (Gather.values table keys, BitVec.ofNat 32 (misses table keys)) := by
  have scan : gather.provider.run [table,keys] [] =
      finish (keys.foldl (step table) (0,[])) := by
    unfold Func.run Func.pass
    rw [checked]
    let start := (gather.provider.start [table,keys] []).write "misses" 0
    exact congrArg finish (scanned (visit_step table keys) rfl 1 start 0)
  rw [scan, collect]
  simp [finish]

theorem peak (table keys : List Word) :
    (gather.provider.pass [table,keys] []).1.sink.high = (Gather.values table keys).length := by
  rw [Func.peak_eq _ _ _ (by rw [checked]; rfl), run]

theorem misses_add_hits (table keys : List Word) :
    misses table keys + (Gather.values table keys).length = keys.length := by
  induction keys with
  | nil => rfl
  | cons i keys ih =>
    cases hit : table[i.toNat]? <;>
      simp [misses, Gather.values, hit] at ih ⊢ <;> omega

/-- At most one miss is charged per request, so the count cannot wrap. -/
theorem misses_eq_zero (table keys : List Word) (small : keys.length < 2^32) :
    BitVec.ofNat 32 (misses table keys) = 0 ↔ Gather.valid table keys = true := by
  have bound : misses table keys < 2^32 := Nat.lt_of_le_of_lt List.countP_le_length small
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  simp [misses, List.countP_eq_zero, Gather.valid_iff]

theorem no_misses (table keys : List Word) (small : keys.length < 2^32) :
    (gather.provider.run [table,keys] []).2 = 0 ↔ Gather.valid table keys = true := by
  rw [run]
  exact misses_eq_zero table keys small

end Lorenz.Library.GatherCount
