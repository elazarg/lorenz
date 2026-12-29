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

private def roundTrip (m : Module) : IO Unit := do
  match decode m.encode with
  | .error err => throw (IO.userError err)
  | .ok got => unless got = m do throw (IO.userError "binary round trip changed the module")

def binary (out : Option String) : IO Unit := do
  let sample : Module :=
    ⟨1,.save (.bin .mul (.get 0) (.get 0))
      (.ret (.branch (.get 0) (.bin .add (.get 1) (.get 0)) (.const 7))),
      ByteArray.mk #[0,1,2,3]⟩
  roundTrip sum
  roundTrip sample
  if let some path := out then IO.FS.writeBinFile path sample.encode
  for i in [0,1,63,64,127,128,255,256,8191,8192,2^20,2^27,2^30,2^31,2^32-1] do
    for w in [BitVec.ofNat 32 i,-BitVec.ofNat 32 i] do
      roundTrip ⟨0,.ret (.const w),.empty⟩
  for op in [Bin.eq,.ne,.lt,.gt,.le,.ge,.add,.sub,.mul,.div,.rem,.band,.bor,.xor,.shl,.shr] do
    roundTrip ⟨2,.ret (.eqz (.bin op (.get 1) (.get 0))),.empty⟩
  roundTrip ⟨1,.ret strict,.empty⟩
  let bytes := sample.encode
  for n in [:bytes.size] do
    if let .ok _ := decode (bytes.extract 0 n) then throw (IO.userError "accepted truncation")
  let invalid : List Module :=
    [⟨0,.ret (.get 0),.empty⟩,⟨0,.save (.get 0) (.ret (.get 0)),.empty⟩]
  for bad in bytes.push 0 :: invalid.map Module.encode do
    if let .ok _ := decode bad then throw (IO.userError "accepted malformed module")

end TargetTests

def main (args : List String) : IO Unit := do
  TargetTests.binary args.head?
  IO.println "WebAssembly target laws passed"
