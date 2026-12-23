import CoreLinkResult
import PeLinkMachine

/-! What each COFF relocation means. A rule names a formula and the kind
of field that holds its result, and `apply` computes the new field.
The letters are
B the image base, S the symbol, A the addend in the field, P the field,
O the start of the symbol's output section and N that section's number.
S, P and O are relative to the image base. -/
namespace PeLink.Reloc
open CoreLink

inductive Formula where
  /-- B + S + A -/
  | address
  /-- S + A, the RVA of a place in the image. An absolute symbol below
  the image base has none. -/
  | rva
  /-- S + A, which i386 code adds to B modulo 4 GiB -/
  | offset
  /-- S + A - (P + n), where an instruction measures from P + n -/
  | relative (n : Nat)
  /-- The page of S + A less the page of P, in pages -/
  | page
  /-- S + A within its page -/
  | pageOffset
  /-- S + A - O -/
  | sectionOffset
  /-- The low 12 bits of S + A - O -/
  | sectionLow
  /-- The bits of S + A - O above those -/
  | sectionHigh
  /-- N + A -/
  | sectionNumber
  deriving DecidableEq, Repr, Inhabited

inductive Fit where
  /-- Arithmetic is modulo the width of the field. -/
  | wrap
  | signed
  /-- Either reading of the field may be the one the program uses. -/
  | either
  /-- BFD's test: the bits that do not fit are all zeros or all ones. -/
  | bitfield
  deriving DecidableEq, Repr, Inhabited

/-- Where the result goes and where the addend is found. -/
inductive Field where
  | bytes (width : Nat) (fit : Fit)
  /-- The 21-bit immediate of ADR and ADRP -/
  | adr
  /-- The 12-bit immediate of ADD -/
  | add
  /-- The 12-bit immediate of a load or store, in units of its size -/
  | access
  /-- The 26-bit immediate of B and BL, in instructions -/
  | branch26
  /-- The 19-bit immediate of B.cond and CBZ -/
  | branch19
  /-- The 14-bit immediate of TBZ -/
  | branch14
  deriving DecidableEq, Repr, Inhabited

structure Rule where
  formula : Formula
  field : Field
  deriving DecidableEq, Repr, Inhabited

/-- Every relocation type has one of these entries. -/
inductive Entry where
  /-- The relocation changes nothing. -/
  | none
  | rule (r : Rule)
  | refused (reason : String)
  deriving DecidableEq, Repr, Inhabited

/-- Who gives the types from 0x0e to 0x14 their meaning. GNU as writes
some that Microsoft numbered differently or not at all. -/
inductive Dialect where
  | microsoft | gnu
  deriving DecidableEq, Repr, Inhabited

private def bytes (f : Formula) (width : Nat) (fit : Fit) : Entry := .rule ⟨f,.bytes width fit⟩

private def unknown : Entry := .refused "not a relocation type of this machine"
private def token : Entry := .refused "CLR tokens need a managed code linker"
private def short : Entry := .refused "7-bit section offsets are not used by any compiler"

/-- BFD's narrow fields. It measures every relative one from four bytes
past the field, and the assembler puts the difference in the addend. -/
private def narrow : Nat → Entry
  | 0x0f => bytes .address 1 .bitfield
  | 0x10 => bytes .address 2 .bitfield
  | 0x11 => bytes .address 4 .bitfield
  | 0x12 => bytes (.relative 4) 1 .signed
  | 0x13 => bytes (.relative 4) 2 .signed
  | 0x14 => bytes (.relative 4) 4 .signed
  | _ => unknown

def x64 (d : Dialect) : Nat → Entry
  | 0x00 => .none                               -- ABSOLUTE
  | 0x01 => bytes .address 8 .wrap              -- ADDR64
  | 0x02 => bytes .address 4 .either            -- ADDR32
  | 0x03 => bytes .rva 4 .either                -- ADDR32NB
  | 0x04 => bytes (.relative 4) 4 .signed       -- REL32
  | 0x05 => bytes (.relative 5) 4 .signed       -- REL32_1, with one byte after the field
  | 0x06 => bytes (.relative 6) 4 .signed
  | 0x07 => bytes (.relative 7) 4 .signed
  | 0x08 => bytes (.relative 8) 4 .signed
  | 0x09 => bytes (.relative 9) 4 .signed
  | 0x0a => bytes .sectionNumber 2 .wrap        -- SECTION
  | 0x0b => bytes .sectionOffset 4 .either      -- SECREL
  | 0x0c => short                               -- SECREL7
  | 0x0d => token                               -- TOKEN
  | 0x0e => bytes (.relative 8) 8 .wrap         -- R_AMD64_PCRQUAD, Microsoft's SREL32
  | c => match d with
    | .gnu => narrow c
    | .microsoft => match c with
      | 0x0f | 0x10 => .refused "span-dependent values are not used by any compiler"  -- PAIR, SSPAN32
      | _ => unknown

/-- Sums of 32 bits wrap at 4 GiB, as they do when the processor adds. -/
def i386 (d : Dialect) : Nat → Entry
  | 0x00 => .none                               -- ABSOLUTE
  | 0x01 | 0x02 => .refused "16-bit relocations are not used by any compiler"  -- DIR16, REL16
  | 0x06 => bytes .address 4 .wrap              -- DIR32
  | 0x07 => bytes .offset 4 .wrap                  -- DIR32NB
  | 0x09 => .refused "Windows has no segment selectors to store"  -- SEG12
  | 0x0a => bytes .sectionNumber 2 .wrap        -- SECTION
  | 0x0b => bytes .sectionOffset 4 .wrap        -- SECREL
  | 0x0c => token                               -- TOKEN
  | 0x0d => short                               -- SECREL7
  | 0x14 => bytes (.relative 4) 4 .wrap         -- REL32
  | 0x11 => match d with                        -- R_RELLONG
    | .gnu => bytes .address 4 .wrap
    | .microsoft => unknown
  | c => match d with
    | .gnu => narrow c
    | .microsoft => unknown

def arm64 : Nat → Entry
  | 0x00 => .none                               -- ABSOLUTE
  | 0x01 => bytes .address 4 .either            -- ADDR32
  | 0x02 => bytes .rva 4 .either                -- ADDR32NB
  | 0x03 => .rule ⟨.relative 0,.branch26⟩       -- BRANCH26
  | 0x04 => .rule ⟨.page,.adr⟩                  -- PAGEBASE_REL21
  | 0x05 => .rule ⟨.relative 0,.adr⟩            -- REL21
  | 0x06 => .rule ⟨.pageOffset,.add⟩            -- PAGEOFFSET_12A
  | 0x07 => .rule ⟨.pageOffset,.access⟩         -- PAGEOFFSET_12L
  | 0x08 => bytes .sectionOffset 4 .either      -- SECREL
  | 0x09 => .rule ⟨.sectionLow,.add⟩            -- SECREL_LOW12A
  | 0x0a => .rule ⟨.sectionHigh,.add⟩           -- SECREL_HIGH12A
  | 0x0b => .rule ⟨.sectionLow,.access⟩         -- SECREL_LOW12L
  | 0x0c => token                               -- TOKEN
  | 0x0d => bytes .sectionNumber 2 .wrap        -- SECTION
  | 0x0e => bytes .address 8 .wrap              -- ADDR64
  | 0x0f => .rule ⟨.relative 0,.branch19⟩       -- BRANCH19
  | 0x10 => .rule ⟨.relative 0,.branch14⟩       -- BRANCH14
  | 0x11 => bytes (.relative 4) 4 .signed       -- REL32
  | _ => unknown

def entry (d : Dialect) : Machine → Nat → Entry
  | .x64 => x64 d
  | .i386 => i386 d
  | .arm64 => arm64

/-- How many bytes of the section the relocation may change. -/
def Field.width : Field → Nat
  | .bytes w _ => w
  | _ => 4

structure Place where
  /-- B -/
  base : Nat
  /-- P -/
  field : Nat
  deriving Repr, Inhabited, DecidableEq

structure Target where
  /-- S. Negative for an absolute symbol below the image base. -/
  rva : Int
  /-- The symbol is a number that does not move with the image. -/
  absolute : Bool := false
  /-- O. An absolute symbol has none for LLD. For GNU ld it is -B, which
  makes the offset the value of the symbol. -/
  origin : Option Int := none
  /-- N, counted from one. An absolute symbol takes the number after the
  last section for LLD, and zero for GNU ld. -/
  number : Option Nat := none
  deriving Repr, Inhabited, DecidableEq

/-- `n` bits of a word from bit `low`. -/
def bits (w low n : Nat) : Nat := w / 2^low % 2^n

/-- Replace those bits. -/
def insert (w low n v : Nat) : Nat := w - bits w low n * 2^low + v % 2^n * 2^low

/-- Two's complement reading of `n` bits. -/
def extend (n v : Nat) : Int := if 2*v < 2^n then v else (v : Int)-(2^n : Nat)

/-- The remainder that `n` bits can store. -/
def low (n : Nat) (v : Int) : Nat := (v % ((2^n : Nat) : Int)).toNat

/-- Log2 of the number of bytes that a load or store moves. Bits 23 and
26 together mark a 16-byte vector. -/
def scale (w : Nat) : Nat :=
  bits w 30 2 + if bits w 23 1 = 1 ∧ bits w 26 1 = 1 then 4 else 0

/-- The number that a field holds. Before linking this is the addend and
afterwards the result. -/
def Field.read : Field → Nat → Int
  | .bytes n _, w => extend (8*n) w
  | .adr, w => extend 21 (bits w 5 19 * 4 + bits w 29 2)
  | .add, w => bits w 10 12
  | .access, w => ((bits w 10 12 * 2^scale w : Nat) : Int)
  | .branch26, w => 4*extend 26 (bits w 0 26)
  | .branch19, w => 4*extend 19 (bits w 5 19)
  | .branch14, w => 4*extend 14 (bits w 5 14)

def Fit.holds (f : Fit) (n : Nat) (v : Int) : Bool :=
  let m : Int := ((2^n : Nat) : Int)
  match f with
  | .wrap => true
  | .signed => decide (-m ≤ 2*v ∧ 2*v < m)
  | .either => decide (-m ≤ 2*v ∧ v < m)
  | .bitfield => decide (-m ≤ v ∧ v < m)

def branch (w low n : Nat) (v : Int) : Result Nat := do
  require (v % 4 = 0) "misaligned branch"
  require (-(2^(n+1) : Nat) ≤ v ∧ v < (2^(n+1) : Nat)) "branch out of range"
  pure (insert w low n (Reloc.low n (v/4)))

/-- Put a number in a field and leave the rest of the word alone. -/
def Field.write (f : Field) (w : Nat) (v : Int) : Result Nat :=
  match f with
  | .bytes n fit => do
    require (fit.holds (8*n) v) s!"value {v} does not fit {8*n} bits"
    pure (low (8*n) v)
  | .adr => do
    require (-2^20 ≤ v ∧ v < 2^20) "address out of range"
    let u := low 21 v
    pure (insert (insert w 5 19 (u/4)) 29 2 (u%4))
  | .add => do
    require (0 ≤ v ∧ v < 4096) "offset does not fit 12 bits"
    pure (insert w 10 12 v.toNat)
  | .access => do
    require (0 ≤ v ∧ v < 4096) "offset does not fit 12 bits"
    require (v % (2^scale w : Nat) = 0) "misaligned load or store"
    pure (insert w 10 12 (v / (2^scale w : Nat)).toNat)
  | .branch26 => branch w 0 26 v
  | .branch19 => branch w 5 19 v
  | .branch14 => branch w 5 14 v

def section? (v : Option α) : Result α :=
  v.elim (.error "the symbol is not in a section") .ok

/-- The result of a formula for a given addend. -/
def Formula.compute (f : Formula) (p : Place) (t : Target) (a : Int) : Result Int :=
  match f with
  | .address => .ok (p.base+t.rva+a)
  | .rva => do
    require (t.absolute = false ∨ 0 ≤ t.rva+a) "the symbol is outside the image"
    pure (t.rva+a)
  | .offset => .ok (t.rva+a)
  | .relative n => .ok (t.rva+a-(p.field+n))
  | .page => .ok ((t.rva+a)/4096-(p.field : Int)/4096)
  | .pageOffset => .ok ((t.rva+a)%4096)
  | .sectionOffset => return t.rva+a-(← section? t.origin)
  | .sectionLow => return (t.rva+a-(← section? t.origin))%4096
  | .sectionHigh => return (t.rva+a-(← section? t.origin))/4096
  | .sectionNumber => return (← section? t.number)+a

/-- The addend is in the field and in the relocation record. Only one of
them is ever nonzero in the machines here. -/
def Rule.value (r : Rule) (p : Place) (t : Target) (extra : Int) (w : Nat) : Result Int :=
  r.formula.compute p t (r.field.read w+extra)

/-- `movz` of a 16-bit number into the register that `w` sets. -/
def movz (w v : Nat) : Nat := 0xd2800000 + v*32 + w%32

/-- An absolute symbol can be out of reach of ADR and ADRP. A small one,
such as a missing weak symbol at zero, still fits the instruction if the
link replaces it with MOVZ. -/
def Rule.constant (r : Rule) (p : Place) (t : Target) (extra : Int) (w : Nat) : Option Nat :=
  let v := p.base+t.rva+(r.field.read w+extra)
  let v := if r.formula = .page then v/4096*4096 else v
  if r.field = .adr ∧ t.absolute = true ∧ 0 ≤ v ∧ v < 65536 then some (movz w v.toNat) else none

/-- The linked contents of the field `w`. -/
def Rule.apply (r : Rule) (p : Place) (t : Target) (extra : Int) (w : Nat) : Result Nat := do
  match r.field.write w (← r.value p t extra w) with
  | .ok out => .ok out
  | .error e => (r.constant p t extra w).elim (.error e) .ok

/-- IMAGE_REL_BASED_* for a field that the loader must move with the
image. -/
def Rule.rebase (r : Rule) (t : Target) : Result (Option Nat) :=
  if r.formula ≠ .address ∨ t.absolute = true then .ok none else
  match r.field with
  | .bytes 8 _ => .ok (some 10)   -- DIR64
  | .bytes 4 _ => .ok (some 3)    -- HIGHLOW
  | .bytes 2 _ => .ok (some 2)    -- LOW
  | _ => .error "the loader cannot move an address this narrow"

end PeLink.Reloc
