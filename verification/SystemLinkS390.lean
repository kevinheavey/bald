import SystemLinkReloc
import RelrNumber

/-! The relocations of 64-bit z/Architecture. Instructions lie at even addresses,
so distances in them count halfwords. -/
namespace SystemLink.S390
open Rule

/-- A distance in halfwords that fills a field. -/
private def double (value : Value) (count width : Nat) : Rule :=
  {value, width, fit := .signed, bits := count+1, scale := 2, parts := [⟨1,count,0,0⟩]}

/-- The unsigned displacement at the end of a halfword. -/
private def short (value : Value) : Rule := {value, width := 2, fit := .unsigned, bits := 12, parts := [⟨0,12,0,0⟩]}

/-- The signed displacement in two parts, the low one first. -/
private def long (value : Value) : Rule :=
  {value, width := 4, fit := .signed, bits := 20, parts := [⟨0,12,16,0⟩,⟨12,8,8,0⟩]}

def rule : Nat → Option Rule
  | 1 => some (whole .address 1 .either)          -- 8
  | 2 => some (short .address)                    -- 12
  | 3 => some (whole .address 2 .either)          -- 16
  | 4 => some (whole .address 4 .either)          -- 32
  | 5 => some (whole .relative 4 .signed)         -- PC32
  | 6 | 29 => some (short (.slotOffset .address)) -- GOT12, GOTPLT12
  | 7 | 31 => some (whole (.slotOffset .address) 4 .signed)  -- GOT32, GOTPLT32
  | 8 => some (whole .branch 4 .signed)           -- PLT32
  | 13 => some (whole .fromTable 4 .signed)       -- GOTOFF32
  | 14 => some (whole .tableRelative 8 .wrap)     -- GOTPC
  | 15 | 30 => some (whole (.slotOffset .address) 2 .signed)
  | 16 => some (whole .relative 2 .signed)        -- PC16
  | 17 => some (double .relative 16 2)            -- PC16DBL
  | 18 => some (double .branch 16 2)              -- PLT16DBL
  | 19 => some (double .relative 32 4)            -- PC32DBL
  | 20 => some (double .branch 32 4)              -- PLT32DBL
  | 21 => some (double .tableRelative 32 4)       -- GOTPCDBL
  | 22 => some (whole .address 8 .wrap)           -- 64
  | 23 => some (whole .relative 8 .wrap)          -- PC64
  | 24 | 32 => some (whole (.slotOffset .address) 8 .wrap)
  | 25 => some (whole .branch 8 .wrap)            -- PLT64
  | 26 | 33 => some (double (.slotRelative .address) 32 4)   -- GOTENT, GOTPLTENT
  | 27 => some (whole .fromTable 2 .signed)       -- GOTOFF16
  | 28 => some (whole .fromTable 8 .wrap)         -- GOTOFF64
  | 34 => some (whole .branchFromTable 2 .signed) -- PLTOFF16
  | 35 => some (whole .branchFromTable 4 .signed)
  | 36 => some (whole .branchFromTable 8 .wrap)
  | 40 => some (whole (.slotOffset .general) 4 .signed)      -- TLS_GD32
  | 41 => some (whole (.slotOffset .general) 8 .wrap)        -- TLS_GD64
  | 42 => some (short (.slotOffset .threadOffset))           -- TLS_GOTIE12
  | 43 => some (whole (.slotOffset .threadOffset) 4 .signed)
  | 44 => some (whole (.slotOffset .threadOffset) 8 .wrap)
  | 45 => some (whole (.slotOffset .module) 4 .signed)       -- TLS_LDM32
  | 46 => some (whole (.slotOffset .module) 8 .wrap)
  | 47 => some (whole (.slotAddress .threadOffset) 4 .either)      -- TLS_IE32
  | 48 => some (whole (.slotAddress .threadOffset) 8 .wrap)
  | 49 => some (double (.slotRelative .threadOffset) 32 4)   -- TLS_IEENT
  | 50 => some (whole .threadOffset 4 .signed)    -- TLS_LE32
  | 51 => some (whole .threadOffset 8 .wrap)
  | 52 => some (whole .templateOffset 4 .signed)  -- TLS_LDO32
  | 53 => some (whole .templateOffset 8 .wrap)
  | 57 => some (long .address)                    -- 20
  | 58 | 59 => some (long (.slotOffset .address)) -- GOT20, GOTPLT20
  | 60 => some (long (.slotOffset .threadOffset)) -- TLS_GOTIE20
  | 62 => some {double .relative 12 2 with parts := [⟨1,12,0,0⟩]}  -- PC12DBL
  | 63 => some {double .branch 12 2 with parts := [⟨1,12,0,0⟩]}
  | 64 => some (double .relative 24 3)            -- PC24DBL
  | 65 => some (double .branch 24 3)
  | _ => none

/-- GCC writes the address of a function in LARL like a call. A PLT entry only
does for it if the whole program uses that address. -/
def address (data : ByteArray) (r : Nat) : Bool :=
  2 ≤ r && Relr.Elf.bytes data (r-2) == 0xc0 && Relr.Elf.bytes data (r-1) % 16 == 0

/-- Notes about the load and the calls of thread-local accesses. -/
def marker (code : Nat) : Bool := [37,38,39].contains code

end SystemLink.S390
