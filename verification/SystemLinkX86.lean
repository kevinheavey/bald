import SystemLinkReloc

/-! The relocations of x86-64. -/
namespace SystemLink.X86
open Rule

def rule : Nat → Option Rule
  | 1 => some (whole .address 8 .wrap)            -- 64
  | 2 => some (whole .relative 4 .signed)         -- PC32
  | 3 => some (whole (.slotOffset .address) 4 .signed)       -- GOT32
  | 4 => some (whole .branch 4 .signed)           -- PLT32
  | 9 | 41 | 42 | 43 | 46 | 49 =>                 -- GOTPCREL and its relaxable forms
    some (whole (.slotRelative .address) 4 .signed)
  | 10 => some (whole .address 4 .unsigned)       -- 32
  | 11 => some (whole .address 4 .signed)         -- 32S
  | 12 => some (whole .address 2 .either)         -- 16
  | 13 => some (whole .relative 2 .signed)        -- PC16
  | 14 => some (whole .address 1 .either)         -- 8
  | 15 => some (whole .relative 1 .signed)        -- PC8
  | 17 => some (whole .templateOffset 8 .wrap)    -- DTPOFF64
  | 18 => some (whole .threadOffset 8 .wrap)      -- TPOFF64
  | 19 => some (whole (.slotRelative .general) 4 .signed)       -- TLSGD
  | 20 => some (whole (.slotRelative .module) 4 .signed)        -- TLSLD
  | 21 => some (whole .templateOffset 4 .signed)  -- DTPOFF32
  | 22 | 44 | 47 | 50 =>                          -- GOTTPOFF and its APX forms
    some (whole (.slotRelative .threadOffset) 4 .signed)
  | 23 => some (whole .threadOffset 4 .signed)    -- TPOFF32
  | 24 => some (whole .relative 8 .wrap)          -- PC64
  | 25 => some (whole .fromTable 8 .wrap)         -- GOTOFF64
  | 26 => some (whole .tableRelative 4 .signed)   -- GOTPC32
  | 27 | 30 => some (whole (.slotOffset .address) 8 .wrap)      -- GOT64, GOTPLT64
  | 28 => some (whole (.slotRelative .address) 8 .wrap)         -- GOTPCREL64
  | 29 => some (whole .tableRelative 8 .wrap)     -- GOTPC64
  | 31 => some (whole .branchFromTable 8 .wrap)   -- PLTOFF64
  | 32 => some (whole .size 4 .unsigned)          -- SIZE32
  | 33 => some (whole .size 8 .wrap)              -- SIZE64
  | 34 | 45 | 48 | 51 =>                          -- GOTPC32_TLSDESC and its APX forms
    some (whole (.slotRelative .descriptor) 4 .signed)
  | _ => none

/-- TLSDESC_CALL marks an instruction and changes no bytes. -/
def marker (code : Nat) : Bool := code == 35

end SystemLink.X86
