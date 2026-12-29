import Lorenz.Gpu.Metadata

/-!
# Read a linked gfx90a code object

This reader recognizes LLVM 21's single-kernel, unstripped ELF64 HSA
layout for `run`. The metadata size, function size and linker comment
length determine all offsets. Check both the section and load views of the
file against that layout, including both symbol tables and the kernel
entry offset. No relocations or additional entry points are admitted.

The result describes the bytes and the resources declared by the object.
Checking the instructions against those declarations and the Lorenz helper is
a separate obligation. This module neither loads nor executes the object.
-/
namespace Lorenz.Gpu.Elf

structure Image extends Metadata where
  code : ByteArray
  descriptor : ByteArray
  usesVcc : Bool

def maxBytes := 1024 * 1024
def maxCodeBytes := 256 * 1024

private abbrev Check := Except String

private def need (ok : Bool) (reason : String) : Check Unit := do
  unless ok do throw ("invalid gfx90a ELF: " ++ reason)

private def slice (b : ByteArray) (off size : Nat) : Check ByteArray := do
  need (off + size ≤ b.size) "truncated record"
  return b.extract off (off+size)

/-- Little endian. All widths are fixed by the schema. -/
private def uint (b : ByteArray) (off width : Nat) : Check Nat := do
  let mut result := 0
  for i in [:width] do
    let j := off + (width - 1 - i)
    if h : j < b.size then result := 256*result + b[j].toNat
    else throw "truncated gfx90a ELF field"
  return result

private def fields (b : ByteArray) (off : Nat) (schema : List (Nat × Nat))
    (label : String) : Check Unit := do
  let mut pos := off
  for (size,expected) in schema do
    need ((← uint b pos size) == expected) s!"unexpected {label} field at byte {pos}"
    pos := pos + size

private def words (b : ByteArray) (off width : Nat) (values : List Nat) (label : String) :=
  fields b off (values.map (width,·)) label

private def contents (b : ByteArray) (off : Nat) (expected : ByteArray)
    (label : String) : Check Unit := do
  need ((← slice b off expected.size) == expected) s!"wrong {label}"

/-- Validate the parts independent of the payloads before reading offsets. -/
private def header (b : ByteArray) : Check Nat := do
  need (512+15*64 ≤ b.size && b.size ≤ maxBytes) "file size outside the supported range"
  let sh := b.size - 15*64
  -- ELF64, little endian, AMDGPU HSA v6, shared object for gfx90a.
  contents b 0 ⟨#[0x7f,69,76,70,2,1,1,64,4,0,0,0,0,0,0,0]⟩ "ELF identification"
  fields b 16 [(2,3),(2,224),(4,1),(8,0),(8,64),(8,sh),(4,0x53f),
    (2,64),(2,56),(2,8),(2,64),(2,15),(2,13)] "ELF header"
  return sh

private structure Layout where
  noteSize : Nat
  dynsym : Nat
  kd : Nat
  text : Nat
  codeSize : Nat
  textSize : Nat
  dynamic : Nat
  relroSize : Nat
  commentSize : Nat
  symtab : Nat
  shstr : Nat
  strtab : Nat
  sh : Nat

private def makeLayout (b : ByteArray) (sh : Nat) : Check Layout := do
  -- PT_NOTE directly follows the eight program headers. Its sole note
  -- has a 12-byte header and the padded name "AMDGPU".
  let payload ← uint b 516 4
  need (payload ≤ MsgPack.maxBytes) "metadata too large"
  let noteSize := 20 + roundUp payload 4
  let dynsym := roundUp (512+noteSize) 8
  -- Three 24-byte symbols, two name hash tables and the dynamic strings.
  let kd := roundUp (dynsym+72+36+32+12) 64
  let text := roundUp (kd+64) 256
  let codeSize ← uint b (dynsym+24+16) 8
  need (0 < codeSize && codeSize ≤ maxCodeBytes && codeSize % 4 == 0) "unsupported run size"
  -- Alignment nops and LLVM's 256-instruction post-kernel padding.
  let textSize := roundUp codeSize 64 + 1024
  let dynamic := text + textSize
  let relroSize := roundUp (dynamic+112) 4096 - dynamic
  let commentSize ← uint b (sh+11*64+32) 8
  need (commentSize ≤ 1024) "linker comment too long"
  let symtab := roundUp (dynamic+112+commentSize) 8
  let shstr := symtab+12*24
  let strtab := shstr+133
  need (roundUp (strtab+163) 8 == sh) "section table position"
  return ⟨noteSize,dynsym,kd,text,codeSize,textSize,dynamic,relroSize,commentSize,
    symtab,shstr,strtab,sh⟩

private def Layout.entry (l : Layout) := l.text + 4096
private def Layout.rw (l : Layout) := l.dynamic + 8192

private def programs (b : ByteArray) (l : Layout) : Check Unit := do
  let ph := fun (i tag flags off addr file mem alignment : Nat) =>
    fields b (64+56*i) [(4,tag),(4,flags),(8,off),(8,addr),(8,addr),
      (8,file),(8,mem),(8,alignment)] s!"program header {i}"
  ph 0 6 4 64 64 448 448 8
  ph 1 1 4 0 0 (l.kd+64) (l.kd+64) 4096
  ph 2 1 5 l.text l.entry l.textSize l.textSize 4096
  ph 3 1 6 l.dynamic l.rw 112 l.relroSize 4096
  ph 4 2 6 l.dynamic l.rw 112 112 8
  ph 5 0x6474e552 4 l.dynamic l.rw 112 l.relroSize 1
  ph 6 0x6474e551 6 0 0 0 0 0
  ph 7 4 4 512 512 l.noteSize l.noteSize 4

private def strings (names : List String) :=
  (String.intercalate "\x00" ("" :: names ++ [""])).toUTF8

private def sections (b : ByteArray) (l : Layout) : Check Unit := do
  let names := [".note",".dynsym",".gnu.hash",".hash",".dynstr",".rodata",".text",
    ".dynamic",".relro_padding",".AMDGPU.gpr_maximums",".comment",".symtab",".shstrtab",".strtab"]
  contents b l.shstr (strings names) "section names"
  let sec := fun (i name kind flags addr off size link info alignment stride : Nat) =>
    fields b (l.sh+64*i) [(4,name),(4,kind),(8,flags),(8,addr),(8,off),(8,size),
      (4,link),(4,info),(8,alignment),(8,stride)] s!"section {i}"
  let d := l.dynsym
  let rest := l.dynamic+112
  sec 0 0 0 0 0 0 0 0 0 0 0
  sec 1 1 7 2 512 512 l.noteSize 0 0 4 0
  sec 2 7 11 2 d d 72 5 1 8 24
  sec 3 15 0x6ffffff6 2 (d+72) (d+72) 36 2 0 8 0
  sec 4 25 5 2 (d+108) (d+108) 32 2 0 4 4
  sec 5 31 3 2 (d+140) (d+140) 12 0 0 1 0
  sec 6 39 1 2 l.kd l.kd 64 0 0 64 0
  sec 7 47 1 6 l.entry l.text l.textSize 0 0 256 0
  sec 8 53 6 3 l.rw l.dynamic 112 5 0 8 16
  sec 9 62 8 3 (l.rw+112) rest (l.relroSize-112) 0 0 1 0
  sec 10 77 1 0 0 rest 0 0 0 1 0
  sec 11 98 1 48 0 rest l.commentSize 0 0 1 1
  sec 12 107 2 0 0 l.symtab 288 14 10 8 24
  sec 13 115 3 0 0 l.shstr 133 0 0 1 0
  sec 14 125 3 0 0 l.strtab 163 0 0 1 0

/-- The only externally visible names are `run` and `run.kd`. Match both
hash indexes, both symbols and the entire dynamic table. -/
private def dynamicSymbols (b : ByteArray) (l : Layout) : Check Unit := do
  let d := l.dynsym
  words b d 8 [0,0,0] "null dynamic symbol"
  fields b (d+24) [(4,1),(1,0x12),(1,3),(2,7),(8,l.entry),(8,l.codeSize),
    (4,5),(1,0x11),(1,0),(2,6),(8,l.kd),(8,64)] "run or run.kd"
  words b (d+72) 4 [1,1,1,26,0x04000044,0x00800000,1,0x0b88a75a,0x1a4d72f7]
    "GNU symbol hash table"
  words b (d+108) 4 [3,3,2,0,1,0,0,0] "symbol hash table"
  contents b (d+140) (strings ["run","run.kd"]) "dynamic symbol names"
  words b l.dynamic 8 [6,d,11,24,5,d+140,10,12,0x6ffffef5,d+72,4,d+108,0,0] "dynamic table"

private def symbols (b : ByteArray) (l : Layout) (m : Metadata) : Check Bool := do
  let names := ["run.private_seg_size","run.num_vgpr","run.num_agpr",
    "run.numbered_sgpr","run.uses_vcc","run.uses_flat_scratch",
    "run.has_dyn_sized_stack","run.has_recursion","run","run.kd","_DYNAMIC"]
  contents b l.strtab (strings names) "symbol names"
  let s := l.symtab
  let sym := fun (i name info visibility sectionId val size : Nat) =>
    fields b (s+24*i) [(4,name),(1,info),(1,visibility),(2,sectionId),(8,val),(8,size)]
      s!"symbol {i}"
  let absolute := fun (i name val : Nat) => sym i name 0 0 0xfff1 val 0
  sym 0 0 0 0 0 0 0
  absolute 1 1 m.kernel.privateBytes
  absolute 2 22 m.kernel.vgprs
  absolute 3 35 0
  -- This XNACK profile reserves four extra SGPRs, including VCC. A
  -- kernel using flat scratch would have a different reservation.
  need (m.kernel.sgprs ≥ (if m.hasHidden then 19 else 11)) "insufficient scalar registers"
  absolute 4 48 (m.kernel.sgprs-4)
  let vcc ← uint b (s+24*5+8) 8
  need (vcc ≤ 1) "invalid VCC flag"
  absolute 5 66 vcc
  absolute 6 79 0
  absolute 7 101 0
  absolute 8 125 0
  sym 9 154 0 2 8 l.rw 0
  sym 10 143 0x12 3 7 l.entry l.codeSize
  sym 11 147 0x11 0 6 l.kd 64
  return vcc == 1

/-- A fixed-width field in the kernel descriptor. -/
def little (b : ByteArray) (offset width : Nat) : Option Nat :=
  (uint b offset width).toOption

/-- LLVM 21 encodes SGPRs in blocks of eight even when physical allocation
uses larger blocks. On gfx90a with no accumulators the VGPR field uses
eight-register blocks and the accumulator offset uses four. See
`getSGPREncodingGranule` and `getVGPREncodingGranule` in
[AMDGPUBaseInfo.cpp](https://github.com/llvm/llvm-project/blob/release/21.x/llvm/lib/Target/AMDGPU/Utils/AMDGPUBaseInfo.cpp). -/
def Metadata.rsrc1 (m : Metadata) :=
  0xaf0000 + (divUp m.kernel.vgprs 8 - 1) + 64*(divUp m.kernel.sgprs 8 - 1)

def Metadata.rsrc2 (m : Metadata) :=
  (if m.hasHidden then 0x39c else 0x8c) + (if m.kernel.privateBytes > 0 then 1 else 0)

/-- All 64 bytes, including the fields reserved by this ABI. -/
def Metadata.Matches (m : Metadata) (kd : ByteArray) (delta : Nat) : Prop :=
  little kd 0 4 = some m.kernel.groupBytes ∧
  little kd 4 4 = some m.kernel.privateBytes ∧
  little kd 8 4 = some m.kernargBytes ∧
  little kd 12 4 = some 0 ∧
  little kd 16 8 = some delta ∧
  little kd 24 20 = some 0 ∧
  little kd 44 4 = some (divUp m.kernel.vgprs 4 - 1) ∧
  little kd 48 4 = some m.rsrc1 ∧
  little kd 52 4 = some m.rsrc2 ∧
  little kd 56 8 = some (if m.hasHidden then 0x3f else 9)

instance (m : Metadata) (kd : ByteArray) (delta : Nat) : Decidable (m.Matches kd delta) := by
  unfold Metadata.Matches
  infer_instance

/-- Read only in-bounds, disjoint records. The executable segment's
virtual address is its file offset plus one 4 KiB page. -/
def imageAt (b : ByteArray) (kdOff text size : Nat) (m : Metadata) (usesVcc : Bool) :
    Except String Image :=
  if kdOff + 64 ≤ text ∧ text + size ≤ b.size ∧ 0 < size ∧ size ≤ maxCodeBytes then
    let kd := b.extract kdOff (kdOff+64)
    if m.Matches kd (text+4096-kdOff) then
      .ok ⟨m,b.extract text (text+size),kd,usesVcc⟩
    else .error "invalid gfx90a ELF: inconsistent kernel descriptor"
  else .error "invalid gfx90a ELF: code or descriptor range"

/-- The sole note has its payload length at byte 516, and its data
immediately after the 12-byte note header and 8-byte padded owner. -/
def readNote (b : ByteArray) : Except String Metadata :=
  match little b 516 4 with
  | none => .error "truncated gfx90a ELF note"
  | some n =>
    if n ≤ MsgPack.maxBytes ∧ 532+n ≤ b.size then
      Metadata.decode (b.extract 532 (532+n))
    else .error "invalid gfx90a ELF: note range"

private def layout (b : ByteArray) : Check Layout := do
  let sh ← header b
  let l ← makeLayout b sh
  programs b l
  sections b l
  dynamicSymbols b l
  let size ← uint b 516 4
  words b 512 4 [7,size,32] "AMDGPU note"
  contents b 524 "AMDGPU\x00\x00".toUTF8 "note owner"
  let padding := l.noteSize-20-size
  words b (532+size) 1 (List.replicate padding 0) "note padding"
  return l

private def termination (b : ByteArray) (l : Layout) (image : Image) : Check Unit := do
  words image.code (l.codeSize-4) 4 [0xbf810000] "s_endpgm"
  let pad := (l.textSize-l.codeSize)/4
  words b (l.text+l.codeSize) 4 (List.replicate pad 0xbf800000) "instruction padding"

def decode (bytes : ByteArray) : Except String Image := do
  let l ← layout bytes
  let m ← readNote bytes
  let usesVcc ← symbols bytes l m
  let image ← imageAt bytes l.kd l.text l.codeSize m usesVcc
  termination bytes l image
  return image

end Lorenz.Gpu.Elf
