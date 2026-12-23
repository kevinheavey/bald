import SystemLinkReloc

/-! The relocations of 64-bit SPARC V9. An address is built from the upper 22 bits
of a word and the 10 or more bits below. -/
namespace SystemLink.Sparc
open Rule

/-- `count` bits from bit `from_`, at the end of an instruction. -/
private def low (value : Value) (from_ count : Nat) (fit : Fit := .wrap) (bits := 64) : Rule :=
  {value, width := 4, fit, bits, parts := [⟨from_,count,0,0⟩]}

private def branch (value : Value) (count : Nat) : Rule :=
  {value, width := 4, fit := .signed, bits := count+2, scale := 4, parts := [⟨2,count,0,0⟩]}

/-- The number of a call to `__tls_get_addr` that names it, unlike the one in
the input. -/
def call : Nat := 0x10012

/-- The upper bits for XOR with a signed lower part. They are inverted if the
value is negative. -/
private def flipped (value : Value) : Rule :=
  {value, width := 4, fit := .signed, bits := 33, shape := .magnitude, parts := [⟨10,22,0,0⟩]}

/-- The lower part has three more bits, which repeat the sign. -/
private def signs (value : Value) : Rule :=
  {value, width := 4, fit := .wrap, bits := 64, parts := [⟨0,10,0,0⟩,⟨40,3,10,0⟩]}

private def plain : Nat → Option Rule
  | 1 => some (whole .address 1 .either)          -- 8
  | 2 | 55 => some (whole .address 2 .either)     -- 16, UA16
  | 3 | 23 => some (whole .address 4 .either)     -- 32, UA32
  | 4 => some (whole .relative 1 .signed)         -- DISP8
  | 5 => some (whole .relative 2 .signed)
  | 6 => some (whole .relative 4 .signed)
  | 7 | 18 | 0x10012 => some (branch .branch 30)  -- WDISP30, WPLT30
  | 8 => some (branch .branch 22)                 -- WDISP22
  | 9 => some (low .address 10 22 .unsigned 32)   -- HI22
  | 10 => some (low .address 0 22 .either 22)     -- 22
  | 11 => some (low .address 0 13 .either 13)     -- 13
  | 12 => some (low .address 0 10)                -- LO10
  | 13 => some (low (.slotOffset .address) 0 10)  -- GOT10
  | 14 => some (low (.slotOffset .address) 0 13 .signed 13)        -- GOT13
  | 15 => some (low (.slotOffset .address) 10 22 .unsigned 32)     -- GOT22
  | 16 => some (low .relative 0 10)               -- PC10
  | 17 => some (low .relative 10 22 .signed 32)   -- PC22
  | 24 => some (whole .branch 4 .signed)          -- PLT32
  | 30 => some (low .address 0 10 .either 10)     -- 10
  | 31 => some (low .address 0 11 .either 11)     -- 11
  | 32 | 54 => some (whole .address 8 .wrap)      -- 64, UA64
  | 34 => some (low .address 42 22)               -- HH22
  | 35 => some (low .address 32 10)               -- HM10
  | 36 => some (low .address 10 22)               -- LM22
  | 37 => some (low .relative 42 22)              -- PC_HH22
  | 38 => some (low .relative 32 10)
  | 39 => some (low .relative 10 22)
  | 40 =>                                         -- WDISP16
    some {value := .branch, width := 4, fit := .signed, bits := 18, scale := 4, parts := [⟨2,14,0,0⟩,⟨16,2,20,0⟩]}
  | 41 => some (branch .branch 19)                -- WDISP19
  | 43 => some (low .address 0 7 .either 7)       -- 7
  | 44 => some (low .address 0 5 .either 5)
  | 45 => some (low .address 0 6 .either 6)
  | 46 => some (whole .relative 8 .wrap)          -- DISP64
  | 50 => some (low .address 22 22 .unsigned 44)  -- H44
  | 51 => some (low .address 12 10)               -- M44
  | 52 => some (low .address 0 12)                -- L44
  | 56 => some (low (.slotOffset .general) 10 22 .unsigned 32)     -- TLS_GD_HI22
  | 57 => some (low (.slotOffset .general) 0 10)
  | 60 => some (low (.slotOffset .module) 10 22 .unsigned 32)      -- TLS_LDM_HI22
  | 61 => some (low (.slotOffset .module) 0 10)
  | 64 => some (flipped .templateOffset)          -- TLS_LDO_HIX22
  | 65 => some (signs .templateOffset)
  | 67 => some (low (.slotOffset .threadOffset) 10 22 .unsigned 32)      -- TLS_IE_HI22
  | 68 => some (low (.slotOffset .threadOffset) 0 10)
  | 72 => some (flipped .threadOffset)            -- TLS_LE_HIX22
  | 73 => some (signs .threadOffset)
  | 76 => some (whole .templateOffset 4 .signed)  -- TLS_DTPOFF32
  | 77 => some (whole .templateOffset 8 .wrap)
  | 80 => some (flipped .fromTable)               -- GOTDATA_HIX22
  | 81 => some (signs .fromTable)
  | 82 => some (flipped (.slotOffset .address))   -- GOTDATA_OP_HIX22
  | 83 => some (signs (.slotOffset .address))
  | 85 => some (low .address 12 22 .unsigned 34)  -- H34
  | 86 => some (whole .size 4 .unsigned)          -- SIZE32
  | 87 => some (whole .size 8 .wrap)
  | 88 =>                                         -- WDISP10
    some {value := .branch, width := 4, fit := .signed, bits := 12, scale := 4, parts := [⟨2,8,5,0⟩,⟨10,2,19,0⟩]}
  | _ => none

/-- OLO10 has a second, signed addend in the upper bits of its type. The field has 13
bits, so no more of it matters. -/
def canonical (code : Nat) : Nat := if code%256 == 33 then 33+256*(code/256%2^13) else code

def rule (code : Nat) : Option Rule :=
  if code%256 == 33 && code < 2^21 then
    some {value := .address, width := 4, fit := .wrap, bits := 64, parts := [⟨0,13,0,0⟩], shape := .lowPlus (code/256)}
  else plain code

/-- Notes about the instructions of an access through the GOT or to thread-local
storage. -/
def marker (code : Nat) : Bool := [58,62,66,69,70,71,84].contains code

/-- These call `__tls_get_addr`, but name the variable. -/
def calls (code : Nat) : Bool := code == 59 || code == 63

end SystemLink.Sparc
