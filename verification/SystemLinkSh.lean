import SystemLinkReloc

/-! The relocations of little-endian SH-4. Code loads every address from a table of
words near it, so nearly all fields are whole words. -/
namespace SystemLink.Sh
open Rule

def rule : Nat → Option Rule
  | 1 => some (whole .address 4 .wrap)            -- DIR32
  | 2 => some (whole .relative 4 .wrap)           -- REL32
  | 4 =>                                          -- IND12W
    some {value := .branch, width := 2, fit := .signed, bits := 13, scale := 2, parts := [⟨1,12,0,0⟩]}
  | 144 => some (whole (.slotOffset .general) 4 .wrap)       -- TLS_GD_32
  | 145 => some (whole (.slotOffset .module) 4 .wrap)        -- TLS_LD_32
  | 146 => some (whole .templateOffset 4 .wrap)   -- TLS_LDO_32
  | 147 => some (whole (.slotOffset .threadOffset) 4 .wrap)  -- TLS_IE_32
  | 148 => some (whole .threadOffset 4 .wrap)     -- TLS_LE_32
  | 160 | 168 => some (whole (.slotOffset .address) 4 .wrap) -- GOT32, GOTPLT32
  | 161 => some (whole .branch 4 .wrap)           -- PLT32
  | 166 => some (whole .fromTable 4 .wrap)        -- GOTOFF
  | 167 => some (whole .tableRelative 4 .wrap)    -- GOTPC
  | _ => none

/-- Notes for a linker that shortens code. The first three have the distance in the
code already. -/
def marker (code : Nat) : Bool := [3,5,6].contains code || 22 ≤ code && code ≤ 32

/-- Whether the field holds a part of the addend. It does for whole words, although
the relocation has an addend too. -/
def held (code : Nat) : Bool := (rule code).any (·.width == 4)

end SystemLink.Sh
