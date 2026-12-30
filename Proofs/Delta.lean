import Lorenz.Proof
import Lorenz.Codec
import Lorenz.Loan.Each
import Lorenz.Loan.Schedule

/-!
# Delta coding from the exported loans

The two checked loops implement the register transformations in
`Lorenz.Codec`. The same initial sample must be used in both passes.
All arithmetic is on 32-bit words, including wraparound.
-/
namespace Lorenz.Proofs.Delta
open Loan Scalar

def source := include_str "../lib/codec.lorlib"

def parsed (name : String) : Option Func := do
  let some project := Named.embeddedLibrary source | none
  project.lib.loans.find? (·.name == name)

private def pass (name key : String) (body : Block)
    (ok : (Block.loop (Each.loop key) body).indexOK [] = true) : Func :=
  ⟨name, "buf", [], ["previous"], false, .loop (Each.loop key) body, ok, .exact _, false, by simp⟩

private def encodeStep : Block :=
  .seq (.act (.assign "sample" (.bin .sub (.var "sample") (.var "previous"))))
       (.act (.assign "previous" (.bin .add (.var "previous") (.var "sample"))))

private def decodeStep : Block :=
  .seq (.act (.assign "delta" (.bin .add (.var "previous") (.var "delta"))))
       (.act (.assign "previous" (.var "delta")))

def encode : Func := pass "encode" "sample" encodeStep rfl
def decode : Func := pass "decode" "delta" decodeStep rfl

theorem parsed_encode : parsed "encode" = some encode := by kernel_rfl
theorem parsed_decode : parsed "decode" = some decode := by kernel_rfl

theorem encode_cost (n : Nat) : encode.cost n = 9 * n + 1 := by rfl
theorem decode_cost (n : Nat) : decode.cost n = 7 * n + 1 := by rfl

private def remembers (env : Env) (p : Word) := env "previous" = p

private def step (edit : Codec.Registers → Codec.Registers) (p x : Word) : Word × Word :=
  let next := edit ⟨x, p⟩
  (next.item, next.reg)

private theorem scan (edit : Codec.Registers → Codec.Registers) (p : Word) (xs : List Word) :
    Each.scan (step edit) p xs = Codec.transform edit p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [Each.scan, step, Codec.transform, ih]

/-- A visit changes the word at the cursor and carries one register
to the next visit. The loan schedule supplies the writeback. -/
private theorem run {key : String} {body : Block} {edit : Codec.Registers → Codec.Registers}
    (visit : Each.Visit key body (step edit) remembers)
    (name : String) (ok : (Block.loop (Each.loop key) body).indexOK [] = true)
    (xs : List Word) (p : Word) :
    ((pass name key body ok).run xs [] [p]).1 = Codec.transform edit p xs := by
  let f := pass name key body ok
  let s := f.initial xs [] [p]
  have init : remembers s.env p := by
    simp [remembers, s, f, pass, Func.initial, Scope.start, State.env, Std.HashMap.getD_insert]
  have data : s.data.toList = xs := by simp [s, Func.initial]
  have result := Each.run visit s p 0 rfl rfl init
  rw [data, scan] at result
  change (f.execute xs [] [p]).1.data.toList = _
  rw [(f.execute_refines xs [] [p]).1]
  exact result

theorem encode_run (xs : List Word) (p : Word) :
    (encode.run xs [] [p]).1 = Codec.transform Codec.difference p xs := by
  apply run (key := "sample") (body := encodeStep)
  intro n s prev x k active mem
  change s.locals.getD "previous" 0#32 = prev at mem
  simp [encodeStep, Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem, State.act,
    Expr.eval, Expr.run, Bin.eval, State.env, State.put, Std.HashMap.getD_insert,
    active, mem, step, Codec.difference, remembers]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem decode_run (xs : List Word) (p : Word) :
    (decode.run xs [] [p]).1 = Codec.transform Codec.accumulate p xs := by
  apply run (key := "delta") (body := decodeStep)
  intro n s prev x k active mem
  change s.locals.getD "previous" 0#32 = prev at mem
  simp [decodeStep, Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem, State.act,
    Expr.eval, Expr.run, Bin.eval, State.env, State.put, Std.HashMap.getD_insert,
    active, mem, step, Codec.accumulate, remembers]

theorem roundtrip (xs : List Word) (p : Word) :
    (decode.run (encode.run xs [] [p]).1 [] [p]).1 = xs := by
  rw [decode_run, encode_run]
  have h := congrArg Buffer.data (Codec.decode_encode (Buffer.ofList xs) p)
  rw [Codec.decode_data, Codec.encode_data] at h
  exact h

theorem reverse_roundtrip (xs : List Word) (p : Word) :
    (encode.run (decode.run xs [] [p]).1 [] [p]).1 = xs := by
  rw [encode_run, decode_run]
  have h := congrArg Buffer.data (Codec.encode_decode (Buffer.ofList xs) p)
  rw [Codec.encode_data, Codec.decode_data] at h
  exact h

end Lorenz.Proofs.Delta
