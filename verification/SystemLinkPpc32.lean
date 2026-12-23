import SystemLinkReloc

/-! The relocations of 32-bit PowerPC with read-only PLT code. Half of an address
goes into the last two bytes of an instruction, where the field starts. -/
namespace SystemLink.Ppc32
open Rule

private def branch (value : Value) (bits : Nat) : Rule :=
  {value, width := 4, fit := .signed, bits, scale := 4, parts := [⟨2,bits-2,2,0⟩]}

/-- Four numbers for a value: all of it, the low half, the high half, and the
high half rounded for a signed low one. -/
private def halves (value : Value) : Nat → Option Rule
  | 0 => some (whole value 2 (if value == .address then .either else .signed))
  | 1 => some {value, width := 2, fit := .wrap, bits := 32, parts := [⟨0,16,0,0⟩]}
  | 2 => some {value, width := 2, fit := .wrap, bits := 32, parts := [⟨16,16,0,0⟩]}
  | 3 => some {value, width := 2, fit := .wrap, bits := 32, parts := [⟨16,16,0,0x8000⟩]}
  | _ => none

def rule (code : Nat) : Option Rule :=
  match code with
  | 1 | 24 => some (whole .address 4 .wrap)       -- ADDR32, UADDR32
  | 2 => some (branch .address 26)                -- ADDR24
  | 7 | 8 | 9 => some (branch .address 16)        -- ADDR14
  | 10 | 18 | 23 => some (branch .branch 26)      -- REL24, PLTREL24, LOCAL24PC
  | 11 | 12 | 13 => some (branch .branch 16)      -- REL14
  | 25 => some (whole .address 2 .either)         -- UADDR16
  | 26 => some (whole .relative 4 .wrap)          -- REL32
  | 28 => some (whole .branch 4 .wrap)            -- PLTREL32
  | 73 => some (whole .threadOffset 4 .wrap)      -- TPREL32
  | 78 => some (whole .templateOffset 4 .wrap)    -- DTPREL32
  | _ =>
    if 3 ≤ code && code < 7 then halves .address (code-3)                               -- ADDR16
    else if 14 ≤ code && code < 18 then halves (.slotOffset .address) (code-14)         -- GOT16
    else if 69 ≤ code && code < 73 then halves .threadOffset (code-69)                  -- TPREL16
    else if 74 ≤ code && code < 78 then halves .templateOffset (code-74)                -- DTPREL16
    else if 79 ≤ code && code < 83 then halves (.slotOffset .general) (code-79)         -- GOT_TLSGD16
    else if 83 ≤ code && code < 87 then halves (.slotOffset .module) (code-83)          -- GOT_TLSLD16
    else if 87 ≤ code && code < 91 then halves (.slotOffset .threadOffset) (code-87)    -- GOT_TPREL16
    else if 249 ≤ code && code < 253 then halves .relative (code-249)                   -- REL16
    -- PLT16 loads the address of a function, from the table or by its address.
    else if 29 ≤ code && code < 32 then halves (.slotAddress .address) (code-28)
    else if 0x1001d ≤ code && code < 0x10020 then halves (.slotOffset .address) (code-0x1001c)
    else if 0x2001d ≤ code && code < 0x20020 then halves (.slotFrom .address) (code-0x2001c)
    else none

/-- Notes about the instructions of a thread-local access. -/
def marker (code : Nat) : Bool := [67,95,96,119,120].contains code

/-- A call through a register that loads the address from the GOT. Code for
-fpic counts from the table, and code for -fPIC from its own `.got2`. The numbers
of these forms are higher by 0x10000 and 0x20000. -/
def longCall (code : Nat) : Bool := 29 ≤ code && code < 32

/-- The addend of such a call tells other linkers which GOT pointer the caller
has. The PLT code here needs none. -/
def pointed (code : Nat) : Bool := code == 18

end SystemLink.Ppc32
