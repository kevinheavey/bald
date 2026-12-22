import RelrObjects

/-! The simple static linker copies GNU as frame instructions without
interpreting the CFA program. It needs the record boundaries, the CIE
reference, the encoding of the initial PC and the covered code range. -/
namespace LinkObjects.Cfi
open Relr.Elf Relr.Elf.Objects

-- Length, CIE id, version, zR, alignment factors, RA register,
-- augmentation, pcrel|sdata4, def_cfa rsp+8, rip at CFA-8 and two nops.
def cie : List Nat :=
  [20,0,0,0, 0,0,0,0, 1,0x7a,0x52,0, 1,0x78,16,1, 0x1b,12,7,8, 0x90,1,0,0]

/-- GNU as zPLR. The CIE's indirect personality pointer (0x9b)
and each FDE's LSDA and initial PC (0x1b) use signed PC-relative
four-byte displacements. -/
def exceptionCie (pointer : List Nat) : List Nat :=
  [28,0,0,0, 0,0,0,0, 1,0x7a,0x50,0x4c,0x52,0, 1,0x78,16,7,0x9b] ++
    pointer ++ [0x1b,0x1b,12,7,8,0x90,1,0,0]

def isCie (b : ByteArray) (off : Nat) :=
  Relr.Store.read (bytes b) off 24 == cie

/-- The column refers to executable code through the local section
symbol. The nonnegative RELA addend locates a function within it. -/
def codeRange (b : ByteArray) (f : FileInfo) (p len : Nat) : Bool :=
  let slot := number b (p+12) 4
  let addend := number b (p+16) 8
  (f.symbols[slot]?).any fun sym =>
    (f.sections[sym.sect]?).any fun code =>
      slot != 0 && sym.info == 3 && sym.value == 0 && sym.size == 0 &&
      code.kind == 1 && code.flags &&& 7 == 6 &&
      0 < len && len < 2^31 && addend < 2^63 && addend + len ≤ code.size

def stop (b : ByteArray) (s : Section) (off : Nat) :=
  off + 4 + number b (s.start+off) 4

/-- A separate RELA record at the initial PC of every FDE, in order.
The pointer at +4 is the distance back to the start of this CIE group.
A zero-length augmentation leaves the remaining bytes for instructions. -/
def record (b : ByteArray) (f : FileInfo) (s : Section) (off p : Nat) (origin := 0) : Bool :=
  let atFde := s.start + off
  let next := stop b s off
  off + 17 ≤ next && next ≤ s.size && next % 4 == 0 &&
    number b (atFde+4) 4 == off+4-origin && number b (atFde+8) 4 == 0 &&
    number b (atFde+16) 1 == 0 && number b p 8 == off+8 &&
    number b (p+8) 4 == 2 && codeRange b f p (number b (atFde+12) 4)

def records (b : ByteArray) (f : FileInfo) (s : Section) : Nat → List Nat → Bool
  | off, [] => off == s.size
  | off, p :: ps => record b f s off p && records b f s (stop b s off) ps

-- LLVM emits SHT_X86_64_UNWIND for the same zR encoding.
def x86Unwind := 0x70000001

def valid (b : ByteArray) (f : FileInfo) (s : Section) (ps : List Nat) : Bool :=
  (s.kind == 1 || s.kind == x86Unwind) && s.flags == 2 && !ps.isEmpty && isCie b s.start && records b f s 24 ps

/-- GCC's crtend object contributes a single zero length without
a CIE, FDE or relocation table. It is a complete input section. -/
def terminator (b : ByteArray) (s : Section) (tables : List Section) :=
  number b 18 2 == 62 && s.kind == 1 && s.flags == 2 && s.stride == 0 &&
    s.size == 4 && s.start + 4 ≤ b.size && tables.isEmpty &&
    Relr.Store.read (bytes b) s.start 4 == [0,0,0,0]

end LinkObjects.Cfi
