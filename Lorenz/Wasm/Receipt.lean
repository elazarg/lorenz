import Lorenz.Wasm.Encode
import Lorenz.Wasm.Decode
import Lorenz.Stable

/-!
# The pool result ABI

Zero denotes denial. A nonzero byte offset in the fixed data segment
identifies the complete admitted receipt. A refusal stores its cell
threshold. The consumer subtracts its input cell count to recover the
reported shortfall. All fields in a record use unsigned LEB128. A signed
net debit uses even numbers for nonnegative values and odd for negatives.
The reader checks actual bytes, independently of this writer.
Tag 4 publishes a buffer using the same payload as a drop. A consumer
can recover the public sequence without losing the complete release order.
The header and all pre-existing event encodings stay unchanged.
-/
namespace Lorenz.Wasm

structure Receipt where
  charge : Usage
  trace : List Store.Event
  deriving Repr, DecidableEq

def Receipt.anchor (cells : Nat) (r : Receipt) : Receipt :=
  {r with trace := r.trace.map (Store.Event.anchor cells)}

def Receipt.restore (cells : Nat) (r : Receipt) : Receipt :=
  {r with trace := r.trace.map (Store.Event.restore cells)}

@[simp] theorem Receipt.restore_anchor (n : Nat) (r : Receipt) :
    (r.anchor n).restore n = r := by
  simp [anchor,restore,List.map_map,Function.comp_def]

def header := ByteArray.mk #[0x56,0x52,1,0]

private def putDemand (out : ByteArray) (d : Demand) : ByteArray :=
  let net := match d.net with
    | .ofNat n => 2*n
    | .negSucc n => 2*n+1
  putNat (putNat out d.peak) net

private def putMove (out : ByteArray) : Store.Movement → ByteArray
  | .grant n => putNat (out.push 0) n
  | .split n => putNat (out.push 1) n
  | .short n gap => putNat (putNat (out.push 2) n) gap
  | .merge n => putNat (out.push 3) n
  | .spend n => putNat (out.push 4) n
  | .settle n => putNat (out.push 5) n

private def putBuffer (out : ByteArray) (b : Buffer) : ByteArray :=
  b.data.foldl (fun acc w => putNat acc w.toNat) (putNat (putNat out b.cap) b.data.length)

private def putEvent (out : ByteArray) : Store.Event → ByteArray
  | .quota tag movement =>
    let chars := tag.toList
    putMove (chars.foldl (fun acc c => putNat acc c.toNat)
      (putNat (out.push 0) chars.length)) movement
  | .drop b => putBuffer (out.push 1) b
  | .publish b => putBuffer (out.push 4) b
  | .ready width => putNat (out.push 2) width
  | .refused width threshold => putNat (putNat (out.push 3) width) threshold

def Receipt.write (out : ByteArray) (r : Receipt) : ByteArray :=
  let u := r.charge
  let start := putDemand (putDemand (putDemand out u.steps) u.cells) u.frames
  r.trace.foldl putEvent (putNat start r.trace.length)

namespace Read

/-- Protect the checker from a stream of continuation bytes. Amounts
beyond this encoding limit cannot silently wrap into a different bill. -/
private def amount : Parser Nat := do
  let mut n := 0
  let mut scale := 1
  for _ in [:32] do
    let b := (← byte).toNat
    n := n + scale * (b % 128)
    if b < 128 then return n
    scale := scale * 128
  reject "receipt amount exceeds 224 bits"

private def demand : Parser Demand := do
  let peak ← amount
  let k ← amount
  return ⟨peak, if k % 2 == 0 then Int.ofNat (k / 2) else Int.negSucc (k / 2)⟩

private def movement : Parser Store.Movement := do
  match ← byte with
  | 0 => return .grant (← amount)
  | 1 => return .split (← amount)
  | 2 => return .short (← amount) (← amount)
  | 3 => return .merge (← amount)
  | 4 => return .spend (← amount)
  | 5 => return .settle (← amount)
  | _ => reject "unknown quota movement"

private def sequence (item : Parser α) : Parser (List α) := do
  let count ← amount
  let r ← get
  need (count ≤ r.bytes.size - r.pos) "truncated sequence"
  let mut xs := []
  for _ in [:count] do xs := (← item) :: xs
  return xs.reverse

private def scalar : Parser Char := do
  let n ← unsigned
  let c := Char.ofNat n
  need (c.toNat == n) "invalid character"
  return c

private def buffer (action : String) : Parser Buffer := do
  let cap ← amount
  let ws ← sequence (do return BitVec.ofNat 32 (← unsigned))
  if h : ws.length ≤ cap then return ⟨ws,cap,h⟩
  reject s!"{action} exceeds capacity"

private def event : Parser Store.Event := do
  match ← byte with
  | 0 => return .quota (String.ofList (← sequence scalar)) (← movement)
  | 1 => return .drop (← buffer "drop")
  | 4 => return .publish (← buffer "publish")
  | 2 => return .ready (← amount)
  | 3 => return .refused (← amount) (← amount)
  | _ => reject "unknown storage event"

def receipt : Parser Receipt := do
  let u : Usage := ⟨← demand,← demand,← demand⟩
  return ⟨u,← sequence event⟩

end Read

/-- Count the four header bytes and the span consumed by the sequential
reader, including noncanonical LEB encodings. A denial reads no memory. -/
def lookupMeasured (image : ByteArray) (ptr : Word) :
    Except String (Option Receipt × Nat) := do
  if ptr = 0 then return (none,0)
  if image.extract 0 4 != header || ptr.toNat < 4 then throw "invalid receipt pointer or header"
  let (r,stop) ← Read.receipt.run {bytes := image, pos := ptr.toNat}
  if stop.pos < ptr.toNat || image.size < stop.pos then throw "invalid receipt span"
  return (some r,4 + (stop.pos - ptr.toNat))

def lookup (image : ByteArray) (ptr : Word) : Except String (Option Receipt) :=
  (lookupMeasured image ptr).map Prod.fst

def output (image : ByteArray) (ptr : Word) (cells : Nat) : Except String (Option Receipt) :=
  (lookup image ptr).map (Option.map (Receipt.restore cells))

end Lorenz.Wasm
