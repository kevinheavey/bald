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

/-- How a pointer is stored, from its DW_EH_PE byte. -/
structure Encoding where
  width : Nat
  signed : Bool
  /-- Counted from the address of the field itself. -/
  relative : Bool
  deriving DecidableEq, Repr

/-- Two-byte, LEB128 and data-relative pointers are not used in x86-64
objects, and no relocation could fill in most of them. -/
def encoding (n : Nat) : Option Encoding := do
  let relative ← match n/16 with
    | 0 => some false
    | 1 => some true
    | _ => none
  match n%16 with
  | 0 | 4 => return ⟨8,false,relative⟩
  | 12 => return ⟨8,true,relative⟩
  | 3 => return ⟨4,false,relative⟩
  | 11 => return ⟨4,true,relative⟩
  | _ => none

/-- A personality pointer can also name a word holding the address. -/
def personalityEncoding (n : Nat) : Option Encoding := encoding (if 128 ≤ n then n-128 else n)

/-- The one x86-64 relocation type which stores such a pointer. An
unsigned 4-byte distance has none, as code can precede the table. -/
def Encoding.relocation (e : Encoding) : Option Nat :=
  match e.width, e.signed, e.relative with
  | 8, _, false => some 1      -- 64
  | 8, _, true => some 24      -- PC64
  | 4, false, false => some 10 -- 32
  | 4, true, false => some 11  -- 32S
  | 4, true, true => some 2    -- PC32
  | _, _, _ => none

/-- The address that an unwinder reads from a field at `place`. -/
def Encoding.decode (e : Encoding) (place word : Nat) : Nat :=
  let n := 2^(8*e.width)
  let v : Int := if e.signed && decide (n ≤ 2*word) then (word : Int)-n else word
  ((if e.relative then v+place else v) % 2^64).toNat

/-- Skip one LEB128 number. -/
def skipLeb : List Nat → Option (List Nat)
  | x :: xs => if x < 128 then some xs else skipLeb xs
  | [] => none

/-- What the letters after `z` say about the pointers of a CIE and its
FDEs. The personality is given by the distance of its pointer from the
end of the record. Without R, code addresses are absolute. -/
structure Letters where
  personality : Option (Nat × Encoding) := none
  lsda : Option Encoding := none
  code : Encoding := ⟨8,false,false⟩

def augmentation : List Nat → List Nat → Nat → Letters → Option Letters
  | [], _, _, out => some out
  | 0x52 :: cs, enc :: rest, after, out => do
    augmentation cs rest after {out with code := ← encoding enc}
  | 0x4c :: cs, enc :: rest, after, out => do
    augmentation cs rest after {out with lsda := some (← encoding enc)}
  | 0x50 :: cs, enc :: rest, after, out => do
    let e ← personalityEncoding enc
    guard (out.personality.isNone && e.width ≤ rest.length)
    augmentation cs (rest.drop e.width) after {out with personality := some (after+rest.length,e)}
  | 0x53 :: cs, rest, after, out => augmentation cs rest after out
  | _, _, _, _ => none

structure Cie where
  start : Nat
  /-- Section offset of the pointer to the personality routine. -/
  personality : Option (Nat × Encoding)
  lsda : Option Encoding
  code : Encoding

/-- The augmentation length follows the code address and size. -/
def Cie.lengthAt (c : Cie) (e : Entry) := e.start+8+2*c.code.width
def Cie.lsdaAt (c : Cie) (e : Entry) := c.lengthAt e+1

def readCie (b : ByteArray) (base : Nat) (e : Entry) : Option Cie := do
  let body := Relr.Store.read (bytes b) (base+e.start+8) (e.size-8)
  let version :: 0x7a :: rest := body | none
  guard (version == 1 || version == 3)
  let letters := rest.takeWhile (· != 0)
  let rest ← skipLeb (rest.drop (letters.length+1)) >>= skipLeb
  let rest ← if version == 1 then guard (!rest.isEmpty) *> some (rest.drop 1) else skipLeb rest
  let n :: rest := rest | none
  guard (n < 128 && n ≤ rest.length)
  let out ← augmentation letters (rest.take n) (rest.length-n) {}
  return ⟨e.start,out.personality.map fun (p,enc) => (e.finish-p,enc),out.lsda,out.code⟩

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
    Option (List (Nat × Encoding)) := do
  let one := fun o => (rs.filter (·.offset == o)).length == 1
  match e.kind with
  | .stop => return []
  | .cie =>
    let c ← cs.find? (·.start == e.start)
    guard (c.personality.all fun (o,_) => one o)
    return c.personality.toList
  | .fde owner =>
    let c ← cs.find? (·.start == owner)
    let p := e.start+8
    let r ← rs.find? (·.offset == p)
    let w := c.code.width
    guard (c.lsdaAt e ≤ e.finish)
    guard (one p && covers f r (number b (base+p+w) w))
    let n := number b (base+c.lengthAt e) 1
    guard (n < 128 && c.lsdaAt e+n ≤ e.finish)
    let some enc := c.lsda | return [(p,c.code)]
    guard (enc.width ≤ n)
    let q := c.lsdaAt e
    if one q then return [(p,c.code),(q,enc)]
    guard (number b (base+q) enc.width == 0)
    return [(p,c.code)]

/-- Every relocation stores one of those pointers in its own encoding,
so none can change a length, a CIE pointer or an instruction. -/
def described (b : ByteArray) (f : FileInfo) (base : Nat) (es : List Entry) (rs : List Pointer) : Bool :=
  ((es.filter (·.kind == .cie)).mapM (readCie b base)).any fun cs =>
    (es.mapM (pointersOf b f base cs rs)).any fun ps =>
      let known := Std.HashMap.ofList ps.flatten
      rs.all fun r => (known[r.offset]?).any fun e => e.relocation == some r.code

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
      let os := c.personality.toList.map (·.1) ++ if c.lsda.isSome then [c.lsdaAt e] else []
      guard !os.isEmpty
      return (sym.sect,os)
    | _ => none

/-- A record of length zero ends the table for libgcc's registration.
No symbol refers to it, so the linker has to retain it by itself. -/
def ends (b : ByteArray) (s : Section) : Bool :=
  4 ≤ s.size && number b (s.start+s.size-4) 4 == 0 &&
    (entries b s.start s.size).any fun es => es.any (·.kind == .stop)

/-- A field filled in by its relocation leads the unwinder to S + A,
if the value passed the range check of that relocation. -/
theorem Encoding.decode_exact {e : Encoding} (wide : e.width = 4 ∨ e.width = 8) {place : Nat} {target : Int}
    (fits : let v := if e.relative then target-place else target
      e.width = 8 ∨ if e.signed then -2^31 ≤ v ∧ v < 2^31 else 0 ≤ v ∧ v < 2^32) :
    (e.decode place ((if e.relative then target-place else target) % 2^(8*e.width)).toNat : Int) = target % 2^64 := by
  obtain ⟨w,s,r⟩ := e
  simp only at wide fits
  rcases wide with rfl | rfl <;> cases s <;> cases r <;>
    simp [Encoding.decode] at fits ⊢ <;> (try split) <;> omega

/-- An empty section can still supply a label for the first record. -/
def stream (b : ByteArray) (f : FileInfo) (s : Section) (ps : List Nat) : Bool :=
  let rs := pointers b ps
  number b 18 2 == 62 && (s.kind == 1 || s.kind == x86Unwind) && s.flags == 2 &&
    (entries b s.start s.size).any fun es => described b f s.start es rs

end LinkObjects.Cfi
