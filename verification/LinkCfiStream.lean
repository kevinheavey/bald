import LinkCfi
import LinkLayoutCore

/-! Compilers and glibc's startup files emit several CIEs in one input,
with augmentations that the exact GNU as patterns do not cover. Copying
such a section needs its record boundaries, the CIE that each FDE names
and the position and encoding of each pointer. The CFA instructions and
alignment factors stay opaque. -/
namespace LinkObjects.Cfi
open Relr.Elf Relr.Elf.Objects

inductive RecordKind where
  | cie
  | fde (owner : Nat)
  | stop
  deriving DecidableEq, Repr

/-- Offsets are relative to the start of the section. A record covers
its length field and every byte up to the next record. -/
structure Entry where
  start : Nat
  size : Nat
  kind : RecordKind
  deriving DecidableEq, Repr

def Entry.finish (e : Entry) := e.start + e.size

/-- A zero length ends the whole output table. It may only be the last
word of an input. 64-bit DWARF lengths are not used on x86-64 ELF. -/
def readEntry (b : ByteArray) (base size : Nat) (cies : List Nat) (off : Nat) : Option Entry := do
  guard (off+4 ≤ size)
  let n := number b (base+off) 4
  if n == 0 then
    guard (off+4 == size)
    return ⟨off,4,.stop⟩
  guard (n < 0xfffffff0 && off+4+n ≤ size && (4+n) % 4 == 0 && 8 ≤ n)
  let back := number b (base+off+4) 4
  if back == 0 then return ⟨off,4+n,.cie⟩
  guard (back ≤ off+4 && cies.contains (off+4-back) && 16 ≤ n)
  return ⟨off,4+n,.fde (off+4-back)⟩

def entriesFrom (b : ByteArray) (base size : Nat) : Nat → List Nat → Nat → Option (List Entry)
  | 0, _, _ => none
  | fuel+1, cies, off =>
    if off == size then some [] else do
      let e ← readEntry b base size cies off
      let cies := if e.kind == .cie then off :: cies else cies
      return e :: (← entriesFrom b base size fuel cies e.finish)

/-- The records tile the range from the first byte to the last. -/
def entries (b : ByteArray) (base size : Nat) : Option (List Entry) :=
  if size % 4 == 0 && base+size ≤ b.size then entriesFrom b base size (size/4+1) [] 0 else none

/-- Four-byte signed PC-relative pointers, as in the small code model.
A personality pointer can also name a word holding the address. -/
def direct (n : Nat) := n == 0x1b
def pointerForm (n : Nat) := n == 0x1b || n == 0x9b

/-- Skip one LEB128 number. -/
def skipLeb : List Nat → Option (List Nat)
  | x :: xs => if x < 128 then some xs else skipLeb xs
  | [] => none

/-- Read the data that the letters after `z` describe. The result holds
the distance of the personality pointer from the end of the record, and
whether each FDE has an LSDA pointer. R must have been present, since
the default encoding is an absolute address. -/
def augmentation : List Nat → List Nat → Nat → Option Nat → Bool → Bool → Option (Option Nat × Bool)
  | [], _, _, personality, lsda, range => if range then some (personality,lsda) else none
  | 0x52 :: cs, enc :: rest, after, personality, lsda, _ =>
    if direct enc then augmentation cs rest after personality lsda true else none
  | 0x4c :: cs, enc :: rest, after, personality, _, range =>
    if direct enc then augmentation cs rest after personality true range else none
  | 0x50 :: cs, enc :: _ :: _ :: _ :: _ :: rest, after, none, lsda, range =>
    if pointerForm enc then augmentation cs rest after (some (after+rest.length+4)) lsda range else none
  | 0x53 :: cs, rest, after, personality, lsda, range => augmentation cs rest after personality lsda range
  | _, _, _, _, _, _ => none

structure Cie where
  start : Nat
  /-- Section offset of the pointer to the personality routine. -/
  personality : Option Nat
  lsda : Bool

def readCie (b : ByteArray) (base : Nat) (e : Entry) : Option Cie := do
  let body := Relr.Store.read (bytes b) (base+e.start+8) (e.size-8)
  let version :: 0x7a :: rest := body | none
  guard (version == 1 || version == 3)
  let letters := rest.takeWhile (· != 0)
  let rest ← skipLeb (rest.drop (letters.length+1)) >>= skipLeb
  let rest ← if version == 1 then guard (!rest.isEmpty) *> some (rest.drop 1) else skipLeb rest
  let n :: rest := rest | none
  guard (n < 128 && n ≤ rest.length)
  let (p,lsda) ← augmentation letters (rest.take n) (rest.length-n) none false false
  return ⟨e.start,p.map (e.finish - ·),lsda⟩

/-- One relocation of the section, by its offset. -/
structure Pointer where
  offset : Nat
  code : Nat
  symbol : Nat
  addend : Nat

/-- The function starts at a defined place and ends in the same section. -/
def covers (f : FileInfo) (r : Pointer) (len : Nat) : Bool :=
  (f.symbols[r.symbol]?).any fun sym =>
    (f.sections[sym.sect]?).any fun code =>
      let start := LinkLayout.signed64 r.addend + sym.value
      r.symbol != 0 && sym.sect != 0 && code.flags &&& 7 == 6 &&
        decide (0 ≤ start ∧ start + len ≤ code.size)

/-- The pointer fields that a record's augmentation describes. The start
of the code always needs a relocation. A null LSDA has none. -/
def pointersOf (b : ByteArray) (f : FileInfo) (base : Nat) (cs : List Cie) (rs : List Pointer) (e : Entry) :
    Option (List Nat) := do
  let one := fun o => (rs.filter (·.offset == o)).length == 1
  match e.kind with
  | .stop => return []
  | .cie =>
    let c ← cs.find? (·.start == e.start)
    guard (c.personality.all one)
    return c.personality.toList
  | .fde owner =>
    let c ← cs.find? (·.start == owner)
    let p := e.start+8
    let r ← rs.find? (·.offset == p)
    guard (one p && covers f r (number b (base+p+4) 4))
    let n := number b (base+e.start+16) 1
    guard (17 ≤ e.size && n < 128 && 17+n ≤ e.size)
    if !c.lsda then return [p]
    guard (4 ≤ n)
    let q := e.start+17
    if one q then return [p,q]
    guard (number b (base+q) 4 == 0)
    return [p]

/-- Every relocation is a PC-relative word at one of those pointers, so
none can change a length, a CIE pointer or an instruction. -/
def described (b : ByteArray) (f : FileInfo) (base : Nat) (es : List Entry) (rs : List Pointer) : Bool :=
  ((es.filter (·.kind == .cie)).mapM (readCie b base)).any fun cs =>
    (es.mapM (pointersOf b f base cs rs)).any fun ps =>
      let known := Std.HashSet.ofList ps.flatten
      rs.all fun r => r.code == 2 && known.contains r.offset

def pointers (b : ByteArray) (ps : List Nat) : List Pointer :=
  ps.map fun p => ⟨number b p 8,number b (p+8) 4,number b (p+12) 4,number b (p+16) 8⟩

/-- For each FDE, the section holding its code and the offsets of its
LSDA and personality pointers. The code needs both to unwind, although
only this table refers to them. -/
def companions (b : ByteArray) (f : FileInfo) (s : Section) (ps : List Nat) : List (Nat × List Nat) :=
  let es := (entries b s.start s.size).getD []
  let cs := ((es.filter (·.kind == .cie)).mapM (readCie b s.start)).getD []
  let rs := Std.HashMap.ofList ((pointers b ps).map fun r => (r.offset,r))
  es.filterMap fun e => match e.kind with
    | .fde owner => do
      let c ← cs.find? (·.start == owner)
      let sym ← f.symbols[(← rs[e.start+8]?).symbol]?
      let os := c.personality.toList ++ if c.lsda then [e.start+17] else []
      guard !os.isEmpty
      return (sym.sect,os)
    | _ => none

/-- A record of length zero ends the table for libgcc's registration.
No symbol refers to it, so the linker has to retain it by itself. -/
def ends (b : ByteArray) (s : Section) : Bool :=
  4 ≤ s.size && number b (s.start+s.size-4) 4 == 0 &&
    (entries b s.start s.size).any fun es => es.any (·.kind == .stop)

/-- An empty section can still supply a label for the first record. -/
def stream (b : ByteArray) (f : FileInfo) (s : Section) (ps : List Nat) : Bool :=
  let rs := pointers b ps
  number b 18 2 == 62 && (s.kind == 1 || s.kind == x86Unwind) && s.flags == 2 &&
    (entries b s.start s.size).any fun es => described b f s.start es rs

end LinkObjects.Cfi
