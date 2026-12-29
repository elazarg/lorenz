import Lorenz.Wasm.Source

/-! Kernel check of fixed source texts and fixed bytes. No optimizer,
filesystem loader or external proof procedure participates. -/
namespace CompilerProof
open Lorenz Lorenz.Named Lorenz.Store Lorenz.Wasm.Pool

def source : Lorenz.Named.Source :=
  ⟨"exact.lor", [("exact.lorlib", include_str "../examples/quotas/exact.lorlib"),
    ("exact.lor", include_str "../examples/quotas/exact.lor")]⟩

def caps : Spending := [("Calls", 5)]

def expected : Claim := ⟨⟨11,3,1⟩, none, [("Calls", .exact 1)]⟩

def limit : Wasm.Bill := ⟨⟨12,2,2⟩,3,1,153⟩

def bytes := ByteArray.mk #[
  0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00,0x01,0x08,0x01,0x60,0x03,0x7f,0x7f,0x7f,
  0x01,0x7f,0x03,0x02,0x01,0x00,0x05,0x04,0x01,0x01,0x01,0x01,0x07,0x10,0x02,0x03,
  0x72,0x75,0x6e,0x00,0x00,0x06,0x6d,0x65,0x6d,0x6f,0x72,0x79,0x02,0x00,0x0a,0x20,
  0x01,0x1e,0x00,0x20,0x01,0x41,0x03,0x49,0x04,0x7f,0x41,0x00,0x05,0x20,0x00,0x41,
  0x0b,0x4f,0x20,0x02,0x04,0x7f,0x41,0x04,0x05,0x41,0x00,0x0b,0x6c,0x0b,0x0f,0x0b,
  0x0b,0x47,0x01,0x00,0x41,0x00,0x0b,0x41,0x56,0x52,0x01,0x00,0x0b,0x16,0x03,0x00,
  0x01,0x00,0x06,0x00,0x05,0x43,0x61,0x6c,0x6c,0x73,0x00,0x05,0x00,0x05,0x43,0x61,
  0x6c,0x6c,0x73,0x01,0x02,0x00,0x05,0x43,0x61,0x6c,0x6c,0x73,0x01,0x01,0x00,0x05,
  0x43,0x61,0x6c,0x6c,0x73,0x04,0x01,0x00,0x05,0x43,0x61,0x6c,0x6c,0x73,0x03,0x01,
  0x00,0x05,0x43,0x61,0x6c,0x6c,0x73,0x05,0x04]

theorem source_ok : source.checkPool caps expected = true := by decide +kernel

theorem binary_ok : source.checkWasm bytes limit = true := by decide +kernel

theorem delivery (cells : Nat) (room : 3 ≤ cells) (fits : cells < top) :
    Delivers bytes limit expected.goal cells :=
  Lorenz.Named.Source.delivers source_ok binary_ok room
    ⟨show 11 < top by decide, fits, show 1 < top by decide⟩

/-- The named allow-list permits at most five calls. Check how many units
were actually requested before deducing the exact refund. -/
theorem granted :
    (source.client?.map fun x => Grant.amountFor "Calls" x.parsed.pool.grants) = some 5 :=
  by decide +kernel

open Ledger in
theorem refund (cells : Nat) (room : 3 ≤ cells) (fits : cells < top) :
    ∃ r, run bytes (inputs ⟨11,cells,1⟩) limit = some (some r) ∧
      total spend "Calls" r.trace = 1 ∧ total returned "Calls" r.trace = 4 := by
  obtain ⟨x,ok,_,v⟩ := Lorenz.Named.Source.checkWasm_sound source_ok binary_ok
  have abi : InABI ⟨11,cells,1⟩ := ⟨show 11 < top by decide,fits,show 1 < top by decide⟩
  obtain ⟨r,out,_⟩ := delivery cells room fits
  have paid := (ok.linked cells room).spends (tag := "Calls") (n := 1) (by simp [expected,Claim.goal])
  rw [events_eq, ← (v.admitted abi out).2.1] at paid
  have amount := granted
  rw [ok.loaded, Option.map_some, Option.some.injEq] at amount
  have balanced := (v.settles abi out "Calls").2
  rw [amount,paid] at balanced
  exact ⟨r,out,paid,by omega⟩

end CompilerProof

open CompilerProof in
def main : IO Unit := do
  unless source.checkPool caps expected && source.checkWasm bytes limit do
    throw (IO.userError "failed to replay checked deployment")
  if source.checkPool [("Calls",4)] expected then
    throw (IO.userError "accepted a caller grant below the source request")
  if source.checkWasm bytes {limit with ops := 11} then
    throw (IO.userError "ignored the target instruction limit")
  -- Change only the returned amount in the final quota event.
  if source.checkWasm (bytes.set! (bytes.size-1) 3) limit then
    throw (IO.userError "accepted an incorrect refund")
  IO.println "Checked source and WebAssembly refund proof"
