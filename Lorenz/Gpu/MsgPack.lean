import Std

/-!
# A small streaming reader for AMDHSA metadata

MessagePack encodes numbers in network byte order, unlike the surrounding
little-endian ELF. The schema reader consumes one field at a time. There
is no recursion through arbitrary containers, skipping unknown data or
allocation according to an unchecked count.
-/
namespace Lorenz.Gpu.MsgPack

def maxBytes : Nat := 16 * 1024

structure Cursor where
  bytes : ByteArray
  pos : Nat := 0

abbrev Reader := StateT Cursor (Except String)

def reject (reason : String) : Reader α := do
  throw s!"invalid AMDHSA metadata at byte {(← get).pos}: {reason}"

def need (ok : Bool) (reason : String) : Reader Unit := do
  unless ok do reject reason

private def byte : Reader Nat := do
  let c ← get
  if h : c.pos < c.bytes.size then
    set {c with pos := c.pos + 1}
    return c.bytes[c.pos].toNat
  reject "unexpected end"

private def number (length : Nat) : Reader Nat := do
  let mut n := 0
  for _ in [:length] do n := 256*n + (← byte)
  return n

/-- Only unsigned values up to 32 bits occur in the supported schema. -/
def nat : Reader Nat := do
  let tag ← byte
  if tag < 128 then return tag
  match tag with
  | 0xcc => number 1
  | 0xcd => number 2
  | 0xce => number 4
  | _ => reject "expected unsigned integer"

def bool : Reader Bool := do
  match ← byte with
  | 0xc2 => return false
  | 0xc3 => return true
  | _ => reject "expected boolean"

def string : Reader String := do
  let tag ← byte
  let n ← if 0xa0 ≤ tag && tag < 0xc0 then pure (tag - 0xa0)
    else if tag == 0xd9 then byte
    else reject "expected short string"
  let c ← get
  need (c.pos + n ≤ c.bytes.size) "truncated string"
  let some s := String.fromUTF8? (c.bytes.extract c.pos (c.pos+n))
    | reject "invalid UTF-8"
  set {c with pos := c.pos + n}
  return s

def expect (s : String) : Reader Unit := do
  need ((← string) == s) s!"expected '{s}'"

def arraySize : Reader Nat := do
  let tag ← byte
  if 0x90 ≤ tag && tag < 0xa0 then return tag - 0x90
  if tag == 0xdc then return ← number 2
  reject "expected array"

def arrayOf (n : Nat) : Reader Unit := do
  need ((← arraySize) == n) s!"expected {n} elements"

def mapOf (n : Nat) : Reader Unit := do
  let tag ← byte
  let count ← if 0x80 ≤ tag && tag < 0x90 then pure (tag - 0x80)
    else if tag == 0xde then number 2
    else reject "expected map"
  need (count == n) s!"expected {n} fields"

def read (p : Reader α) (bytes : ByteArray) : Except String α := do
  if bytes.size > maxBytes then throw "AMDHSA metadata too large"
  let (x,c) ← p.run {bytes}
  unless c.pos == bytes.size do throw "trailing AMDHSA metadata"
  return x

end Lorenz.Gpu.MsgPack
