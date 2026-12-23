import SystemLinkReloc

/-! The relocations of 64-bit RISC-V. -/
namespace SystemLink.RiscV
open Rule

/-- The upper 20 bits, rounded because the low part is signed. -/
private def upper (value : Value) : Rule :=
  {value, width := 4, fit := .signed, bits := 32, bias := 0x800, parts := [⟨12,20,12,0x800⟩]}

private def load : List Part := [⟨0,12,20,0⟩]
private def store : List Part := [⟨0,5,7,0⟩,⟨5,7,25,0⟩]

private def lower (value : Value) (parts : List Part) : Rule :=
  {value, width := 4, fit := .wrap, bits := 12, parts}

private def jump (width bits : Nat) (parts : List Part) : Rule :=
  {value := .branch, width, fit := .signed, bits, scale := 2, parts}

/-- The value of an instruction that starts a PC-relative pair. -/
def pairValue : Nat → Option Value
  | 20 => some (.slotRelative .address)
  | 21 => some (.slotRelative .threadOffset)
  | 22 => some (.slotRelative .general)
  | 23 => some .relative
  | 62 => some (.slotRelative .descriptor)
  | _ => none

/-- The second relocation of a pair names the first instruction instead of
its own symbol. This is its number once the two have been joined. -/
def joined (first second : Nat) : Nat := 0x10000*first+second

private def second : Nat → Option (List Part)
  | 24 | 63 | 64 => some load
  | 25 => some store
  | _ => none

def rule (code : Nat) : Option Rule :=
  if code ≥ 0x10000 then do
    return lower (← pairValue (code/0x10000)) (← second (code%0x10000))
  else match code with
  | 1 => some (whole .address 4 .either)          -- 32
  | 2 => some (whole .address 8 .wrap)            -- 64
  | 16 => some (jump 4 13 [⟨12,1,31,0⟩,⟨5,6,25,0⟩,⟨1,4,8,0⟩,⟨11,1,7,0⟩])     -- BRANCH
  | 17 => some (jump 4 21 [⟨20,1,31,0⟩,⟨1,10,21,0⟩,⟨11,1,20,0⟩,⟨12,8,12,0⟩]) -- JAL
  | 18 | 19 =>                                    -- CALL, CALL_PLT
    some {value := .branch, width := 8, fit := .signed, bits := 32, bias := 0x800, scale := 2
          parts := [⟨12,20,12,0x800⟩,⟨0,12,52,0⟩]}
  | 20 | 21 | 22 | 23 | 62 => (pairValue code).map upper
  | 26 => some (upper .address)                   -- HI20
  | 27 => some (lower .address load)              -- LO12_I
  | 28 => some (lower .address store)             -- LO12_S
  | 29 => some (upper .threadOffset)              -- TPREL_HI20
  | 30 => some (lower .threadOffset load)
  | 31 => some (lower .threadOffset store)
  | 41 => some (whole (.slotRelative .address) 4 .signed)      -- GOT32_PCREL
  | 44 => some (jump 2 9 [⟨8,1,12,0⟩,⟨3,2,10,0⟩,⟨6,2,5,0⟩,⟨1,2,3,0⟩,⟨5,1,2,0⟩])               -- RVC_BRANCH
  | 45 => some (jump 2 12 [⟨11,1,12,0⟩,⟨4,1,11,0⟩,⟨8,2,9,0⟩,⟨10,1,8,0⟩,⟨6,1,7,0⟩,⟨7,1,6,0⟩,
      ⟨1,3,3,0⟩,⟨5,1,2,0⟩])                       -- RVC_JUMP
  | 57 => some (whole .relative 4 .signed)        -- 32_PCREL
  | 59 => some (whole .branch 4 .signed)          -- PLT32
  | _ => none

/-- TPREL_ADD, RELAX and TLSDESC_CALL allow a linker to change code. -/
def marker (code : Nat) : Bool := [32,51,joined 62 65].contains code

end SystemLink.RiscV
