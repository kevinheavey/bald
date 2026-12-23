import SystemLinkReloc
import RelrNumber

/-! The relocations of 32-bit x86. The instructions have no address relative
to themselves apart from branches, so position-independent code keeps the
address of `.got.plt` in a register and counts from there. Fields wrap at the
size of an address, so every distance fits. -/
namespace SystemLink.I386
open Rule

/-- The number of a GOT access that names no register, added to its own. The
field then holds the address of the entry. -/
def bare : Nat := 0x10000

def rule : Nat → Option Rule
  | 1 => some (whole .address 4 .wrap)            -- 32
  | 2 => some (whole .relative 4 .wrap)           -- PC32
  | 3 | 43 => some (whole (.slotOffset .address) 4 .wrap)    -- GOT32, GOT32X
  | 0x10003 | 0x1002b => some (whole (.slotAddress .address) 4 .wrap)
  | 4 => some (whole .branch 4 .wrap)             -- PLT32
  | 9 => some (whole .fromTable 4 .wrap)          -- GOTOFF
  | 10 => some (whole .tableRelative 4 .wrap)     -- GOTPC
  | 15 => some (whole (.slotAddress .threadOffset) 4 .wrap)  -- TLS_IE
  | 16 => some (whole (.slotOffset .threadOffset) 4 .wrap)   -- TLS_GOTIE
  | 17 => some (whole .threadOffset 4 .wrap)      -- TLS_LE
  | 18 => some (whole (.slotOffset .general) 4 .wrap)        -- TLS_GD
  | 19 => some (whole (.slotOffset .module) 4 .wrap)         -- TLS_LDM
  | 20 => some (whole .address 2 .either)         -- 16
  | 21 => some (whole .relative 2 .either)        -- PC16
  | 22 => some (whole .address 1 .either)         -- 8
  | 23 => some (whole .relative 1 .signed)        -- PC8
  | 32 => some (whole .templateOffset 4 .wrap)    -- TLS_LDO_32
  | 38 => some (whole .size 4 .wrap)              -- SIZE32
  | 39 => some (whole (.slotOffset .descriptor) 4 .wrap)     -- TLS_GOTDESC
  | _ => none

/-- TLS_DESC_CALL marks an instruction and changes no bytes. -/
def marker (code : Nat) : Bool := code == 40

/-- The operand before a field names an address and no register. -/
def absolute (data : ByteArray) (field : Nat) : Bool := field != 0 && Relr.Elf.bytes data (field-1) &&& 0xc7 == 5

end SystemLink.I386
