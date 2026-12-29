import Lorenz.Proof.Client
import Lorenz.Scan

/-! The reference run continues through unpaid gates. Use these examples
to distinguish a hypothetical peak, a concrete error and a sweep error. -/
namespace Lorenz.DeniedExample

private def changed := "pool { array a; reserve a 1 { cancel a; }
    else { push a 1; push a 2; } drop a; }"

private def more := "pool {
  array a;
  reserve a 3 { cancel a; word ok = 1; } else { word ok = 0; }
  push a ok; drop ok; drop a;
}"

def source : Named.Source := Named.Source.single changed

def checkedGate (n : Nat) : Option (Budget × Budget) :=
  match source.client? with
  | none => none
  | some x =>
    match Evaluate.evaluate x.parsed.block.code () 1 (.budget n 0) Evaluate.allowance with
    | .error (.denied (.gate d) _) => some (d.need,d.available)
    | _ => none

example : checkedGate 7 = some (⟨2,1,0⟩, ⟨2,0,0⟩) := by decide +kernel
example : checkedGate 20 = some (⟨2,1,0⟩, ⟨15,0,0⟩) := by decide +kernel

def checkedSweep (src : String) (start n : Nat) : Option (Nat × Budget × Budget) :=
  match (Named.Source.single src).client? with
  | none => none
  | some x =>
    match Evaluate.verifyChecked x.parsed.block.code ⟨n,0,.any,[]⟩ start with
    | .error (.denied s (.gate d) _) => some (s,d.need,d.available)
    | _ => none

example : checkedSweep changed 1 7 =
  some (1, ⟨2,1,0⟩, ⟨2,0,0⟩) := by decide +kernel

def firstFailed (src : String) (start n : Nat) : Option Nat :=
  (checkedSweep src start n).map Prod.fst

example : firstFailed more 3 11 = some 4 := by decide +kernel

def rawPeak (s : Nat) : Option Nat :=
  match source.client? with
  | none => none
  | some x =>
    (Evaluate.run x.parsed.block.code () s none Evaluate.allowance).toOption.map
      (fun r => r.out.2.cells.peak)

example : rawPeak 1 = some 4 := by decide +kernel
example : rawPeak 2 = some 2 := by decide +kernel

end Lorenz.DeniedExample

def main : IO Unit := IO.println "First gate and first failing pool checked"
