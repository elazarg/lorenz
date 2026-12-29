import V.Wasm

/-! Direct checks of the target. No native decision procedure is used. -/
namespace TargetTests
open V.Wasm

private def trap : Expr := .bin .div (.const 5) (.const 0)
private def safe : Expr := .branch (.get 0) (.const 9) trap
private def strict : Expr := .select (.const 9) trap (.get 0)

example : safe.eval (fun _ => 1) = some 9 := by decide
example : strict.eval (fun _ => 1) = none := by decide
example : (Expr.bin .shl (.const 7) (.const 32)).eval (fun _ => 0) = some 7 := by decide
example : safe.cost = ⟨5,2,1⟩ := by decide

private def sum : Module :=
  ⟨1,.save (.bin .mul (.get 0) (.get 0)) (.ret (.bin .add (.get 0) (.get 1))),.empty⟩

example : sum.bill 100 = ⟨⟨8,2,0⟩,2,0,100⟩ := by decide
example : sum.execute 100 (fun _ => 3) (sum.bill 100) = some (12,0) := by decide
example : sum.execute 100 (fun _ => 3) {sum.bill 100 with stack := 1} = none := by decide
example : sum.execute 100 (fun _ => 3) {sum.bill 100 with ops := 7} = none := by decide
example : sum.execute 100 (fun _ => 3) {sum.bill 100 with locals := 1} = none := by decide
example : safe.run (fun _ => 1) 2 [] 5 0 = none := by decide

end TargetTests

def main : IO Unit := IO.println "WebAssembly target laws passed"
