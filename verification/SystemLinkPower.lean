import SystemLinkReloc

/-! The relocations of 64-bit PowerPC with the ELFv2 ABI. Here GOT means the
TOC pointer, which lies 0x8000 bytes into the table. -/
namespace SystemLink.Power
open Rule

inductive Half where
  /-- The whole value in 16 bits. -/
  | all
  | low
  | high
  /-- The high part, rounded because the low part is signed. -/
  | carried
  deriving DecidableEq

/-- An immediate of 16 bits. The DS form of some loads and stores lacks the
two lowest, which belong to the opcode. -/
private def half (value : Value) (h : Half) (ds := false) : Rule :=
  let parts : List Part := if ds then [⟨2,14,2,0⟩] else [⟨0,16,0,0⟩]
  let scale := if ds then 4 else 1
  match h with
  | .all => {value, width := 2, fit := .signed, bits := 16, parts, scale}
  | .low => {value, width := 2, fit := .wrap, bits := 16, parts, scale}
  | .high => {value, width := 2, fit := .signed, bits := 32, parts := [⟨16,16,0,0⟩]}
  | .carried => {value, width := 2, fit := .signed, bits := 32, bias := 0x8000, parts := [⟨16,16,0,0x8000⟩]}

/-- One of the upper halves of a 64-bit value. -/
private def top (value : Value) (from_ bias : Nat) : Rule :=
  {value, width := 2, fit := .wrap, bits := 64, parts := [⟨from_,16,0,bias⟩]}

/-- A prefixed instruction, whose first word has the upper 18 bits. -/
private def prefixed (value : Value) : Rule :=
  {value, width := 8, fit := .signed, bits := 34, parts := [⟨16,18,0,0⟩,⟨0,16,32,0⟩]}

def rule : Nat → Option Rule
  | 1 => some (whole .address 4 .either)          -- ADDR32
  | 38 => some (whole .address 8 .wrap)           -- ADDR64
  | 26 => some (whole .relative 4 .signed)        -- REL32
  | 44 => some (whole .relative 8 .wrap)          -- REL64
  | 3 => some (half .address .all)                -- ADDR16
  | 4 => some (half .address .low)
  | 5 => some (half .address .high)
  | 6 => some (half .address .carried)
  | 39 => some (top .address 32 0)                -- ADDR16_HIGHER
  | 40 => some (top .address 32 0x8000)
  | 41 => some (top .address 48 0)
  | 42 => some (top .address 48 0x8000)
  | 56 => some (half .address .all true)          -- ADDR16_DS
  | 57 => some (half .address .low true)
  | 110 => some (top .address 16 0)               -- ADDR16_HIGH
  | 111 => some (top .address 16 0x8000)
  -- REL24 and its form for callers without a TOC pointer.
  | 10 | 116 => some {value := .branch, width := 4, fit := .signed, bits := 26, scale := 4, parts := [⟨2,24,2,0⟩]}
  | 11 | 12 | 13 =>                               -- REL14
    some {value := .branch, width := 4, fit := .signed, bits := 16, scale := 4, parts := [⟨2,14,2,0⟩]}
  | 249 => some (half .relative .all)             -- REL16
  | 250 => some (half .relative .low)
  | 251 => some (half .relative .high)
  | 252 => some (half .relative .carried)
  | 47 => some (half .fromTable .all)             -- TOC16
  | 48 => some (half .fromTable .low)
  | 49 => some (half .fromTable .high)
  | 50 => some (half .fromTable .carried)
  | 63 => some (half .fromTable .all true)        -- TOC16_DS
  | 64 => some (half .fromTable .low true)
  | 14 => some (half (.slotOffset .address) .all) -- GOT16
  -- An inline call through the PLT can load any copy of the address.
  | 15 | 29 => some (half (.slotOffset .address) .low)
  | 16 | 30 => some (half (.slotOffset .address) .high)
  | 17 | 31 => some (half (.slotOffset .address) .carried)
  | 58 => some (half (.slotOffset .address) .all true)         -- GOT16_DS
  | 59 | 60 => some (half (.slotOffset .address) .low true)
  | 69 => some (half .threadOffset .all)          -- TPREL16
  | 70 => some (half .threadOffset .low)
  | 71 => some (half .threadOffset .high)
  | 72 => some (half .threadOffset .carried)
  | 95 => some (half .threadOffset .all true)
  | 96 => some (half .threadOffset .low true)
  | 74 => some (half .templateOffset .all)        -- DTPREL16
  | 75 => some (half .templateOffset .low)
  | 76 => some (half .templateOffset .high)
  | 77 => some (half .templateOffset .carried)
  | 78 => some (whole .templateOffset 8 .wrap)    -- DTPREL64
  | 101 => some (half .templateOffset .all true)
  | 102 => some (half .templateOffset .low true)
  | 79 => some (half (.slotOffset .general) .all) -- GOT_TLSGD16
  | 80 => some (half (.slotOffset .general) .low)
  | 81 => some (half (.slotOffset .general) .high)
  | 82 => some (half (.slotOffset .general) .carried)
  | 83 => some (half (.slotOffset .module) .all)  -- GOT_TLSLD16
  | 84 => some (half (.slotOffset .module) .low)
  | 85 => some (half (.slotOffset .module) .high)
  | 86 => some (half (.slotOffset .module) .carried)
  | 87 => some (half (.slotOffset .threadOffset) .all true)    -- GOT_TPREL16_DS
  | 88 => some (half (.slotOffset .threadOffset) .low true)
  | 89 => some (half (.slotOffset .threadOffset) .high)
  | 90 => some (half (.slotOffset .threadOffset) .carried)
  | 132 => some (prefixed .relative)              -- PCREL34
  | 133 | 134 | 135 => some (prefixed (.slotRelative .address))            -- GOT_PCREL34, PLT_PCREL34
  | 146 => some (prefixed .threadOffset)          -- TPREL34
  | 147 => some (prefixed .templateOffset)
  | 148 => some (prefixed (.slotRelative .general))            -- GOT_TLSGD_PCREL34
  | 149 => some (prefixed (.slotRelative .module))
  | 150 => some (prefixed (.slotRelative .threadOffset))
  | _ => none

/-- Notes on instructions of TLS accesses and inline PLT calls, on function
entries and on pairs that a linker could shorten. -/
def marker (code : Nat) : Bool := [67,107,108,118,119,120,121,122,123].contains code

/-- The distance from the global to the local entry of a function, from its
st_other. The first computes the TOC pointer from r12. -/
def entryOffset (other : Nat) : Nat :=
  let n := other/32%8
  if n < 2 then 0 else 2^n

end SystemLink.Power
