import SystemLinkReloc

/-! The relocations of 32-bit ARM. A function in the Thumb instruction set has an
odd address, and its symbol has an odd value, so pointers to it are right
without further work. A branch goes to the even address, and its instruction
says which set the target uses. SystemLinkArmCode chooses that instruction. -/
namespace SystemLink.Arm
open Rule

/-- A call that changes the instruction set, as a number of its own. -/
def exchange : Nat := 0x10000

/-- MOVW and MOVT hold half of an address, which starts at bit `from_`. -/
private def half (value : Value) (from_ : Nat) (parts : List Part) : Rule :=
  {value, width := 4, fit := .wrap, bits := 16+from_, parts := parts.map fun p => {p with from_ := p.from_+from_}}

private def armHalf : List Part := [⟨0,12,0,0⟩,⟨12,4,16,0⟩]
private def thumbHalf : List Part := [⟨12,4,0,0⟩,⟨11,1,10,0⟩,⟨0,8,16,0⟩,⟨8,3,28,0⟩]

private def armBranch : Rule :=
  {value := .branch, width := 4, fit := .signed, bits := 26, scale := 4, parts := [⟨2,24,0,0⟩]}

/-- The two halfwords of a long Thumb branch, the first in the low half. -/
private def thumbBranch : Rule :=
  {value := .branch, width := 4, fit := .signed, bits := 25, scale := 2, shape := .thumb
   parts := [⟨12,10,0,0⟩,⟨24,1,10,0⟩,⟨1,11,16,0⟩,⟨22,1,27,0⟩,⟨23,1,29,0⟩]}

def rule : Nat → Option Rule
  | 1 | 27 | 28 | 29 => some armBranch            -- PC24, PLT32, CALL, JUMP24
  | 0x1001c =>                                    -- CALL to Thumb code, by BLX
    some {armBranch with scale := 2, parts := [⟨2,24,0,0⟩,⟨1,1,24,0⟩]}
  | 2 | 38 => some (whole .address 4 .wrap)       -- ABS32, TARGET1
  | 3 => some (whole .relative 4 .wrap)           -- REL32
  | 5 => some (whole .address 2 .either)          -- ABS16
  | 8 => some (whole .address 1 .either)          -- ABS8
  | 10 | 30 => some thumbBranch                   -- THM_CALL, THM_JUMP24
  | 0x1000a =>                                    -- THM_CALL to ARM code, by BLX
    some {thumbBranch with shape := .thumbWord, parts := [⟨12,10,0,0⟩,⟨24,1,10,0⟩,⟨2,10,17,0⟩,⟨22,1,27,0⟩,⟨23,1,29,0⟩]}
  | 24 => some (whole .fromTable 4 .wrap)         -- GOTOFF32
  | 25 => some (whole .tableRelative 4 .wrap)     -- BASE_PREL
  | 26 => some (whole (.slotOffset .address) 4 .wrap)        -- GOT_BREL
  | 41 | 96 => some (whole (.slotRelative .address) 4 .wrap) -- TARGET2, GOT_PREL
  | 42 => some {value := .relative, width := 4, fit := .signed, bits := 31, parts := [⟨0,31,0,0⟩]}       -- PREL31
  | 0x1002a => some {value := .branch, width := 4, fit := .signed, bits := 31, parts := [⟨0,31,0,0⟩]}    -- PREL31 to a PLT entry
  | 43 => some (half .address 0 armHalf)          -- MOVW_ABS_NC
  | 44 => some (half .address 16 armHalf)         -- MOVT_ABS
  | 45 => some (half .relative 0 armHalf)         -- MOVW_PREL_NC
  | 46 => some (half .relative 16 armHalf)        -- MOVT_PREL
  | 47 => some (half .address 0 thumbHalf)        -- THM_MOVW_ABS_NC
  | 48 => some (half .address 16 thumbHalf)
  | 49 => some (half .relative 0 thumbHalf)
  | 50 => some (half .relative 16 thumbHalf)
  | 51 =>                                         -- THM_JUMP19
    some {value := .branch, width := 4, fit := .signed, bits := 21, scale := 2
          parts := [⟨12,6,0,0⟩,⟨20,1,10,0⟩,⟨1,11,16,0⟩,⟨19,1,27,0⟩,⟨18,1,29,0⟩]}
  | 102 => some {value := .branch, width := 2, fit := .signed, bits := 12, scale := 2, parts := [⟨1,11,0,0⟩]}     -- THM_JUMP11
  | 103 => some {value := .branch, width := 2, fit := .signed, bits := 9, scale := 2, parts := [⟨1,8,0,0⟩]}       -- THM_JUMP8
  | 104 => some (whole (.slotRelative .general) 4 .wrap)     -- TLS_GD32
  | 105 => some (whole (.slotRelative .module) 4 .wrap)      -- TLS_LDM32
  | 106 => some (whole .templateOffset 4 .wrap)   -- TLS_LDO32
  | 107 => some (whole (.slotRelative .threadOffset) 4 .wrap)      -- TLS_IE32
  | 108 => some (whole .threadOffset 4 .wrap)     -- TLS_LE32
  | _ => none

/-- V4BX marks a return instruction that ARMv4 lacks. -/
def marker (code : Nat) : Bool := code == 40

/-- The addend in the upper half of an address is not shifted. -/
def implicit (code : Nat) (r : Rule) (word : Nat) : Int :=
  if [44,46,48,50].contains code then r.implicit word / 0x10000 else r.implicit word

end SystemLink.Arm
