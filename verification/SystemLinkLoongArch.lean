import SystemLinkReloc

/-! The relocations of 64-bit LoongArch. The older ones that work on a stack
of values are not supported. -/
namespace SystemLink.LoongArch
open Rule

private def field (value : Value) (fit : Fit) (bits : Nat) (parts : List Part) (scale := 1) (bias := 0) : Rule :=
  {value, width := 4, fit, bits, parts, scale, bias}

private def upper (value : Value) (bias := 0) : Rule := field value .signed 32 [⟨12,20,5,bias⟩] 1 bias
private def lower (value : Value) : Rule := field value .wrap 12 [⟨0,12,10,0⟩]
/-- The third and fourth instruction of a 64-bit address. -/
private def third (value : Value) : Rule := field value .wrap 64 [⟨32,20,5,0⟩]
private def fourth (value : Value) : Rule := field value .wrap 64 [⟨52,12,10,0⟩]
private def words (value : Value) (bits : Nat) (parts : List Part) : Rule := field value .signed bits parts 4

/-- The low part of an address of a GOT pair has the number of an ordinary
GOT access. This is the number for one with a thread-local symbol. -/
def generalLow : Nat := 0x10000

def rule : Nat → Option Rule
  | 0x10000 => some (lower (.slotLow .general))
  | 1 => some (whole .address 4 .either)          -- 32
  | 2 => some (whole .address 8 .wrap)            -- 64
  | 64 => some (words .branch 18 [⟨2,16,10,0⟩])   -- B16
  | 65 => some (words .branch 23 [⟨2,16,10,0⟩,⟨18,5,0,0⟩])     -- B21
  | 66 => some (words .branch 28 [⟨2,16,10,0⟩,⟨18,10,0,0⟩])    -- B26
  | 67 => some (upper .address)                   -- ABS_HI20
  | 68 => some (lower .address)
  | 69 => some (third .address)
  | 70 => some (fourth .address)
  | 71 => some (upper (.pageRelative 0x800))      -- PCALA_HI20
  | 72 => some (lower .pageOffset)
  | 73 => some (third (.pageRest 8))
  | 74 => some (fourth (.pageRest 12))
  | 75 => some (upper (.slotPage .address 0x800)) -- GOT_PC_HI20
  | 76 => some (lower (.slotLow .address))
  | 77 => some (third (.slotRest .address 8))
  | 78 => some (fourth (.slotRest .address 12))
  | 83 => some (upper .threadOffset)              -- TLS_LE_HI20
  | 84 => some (lower .threadOffset)
  | 85 => some (third .threadOffset)
  | 86 => some (fourth .threadOffset)
  | 87 => some (upper (.slotPage .threadOffset 0x800))         -- TLS_IE_PC_HI20
  | 88 => some (lower (.slotLow .threadOffset))
  | 89 => some (third (.slotRest .threadOffset 8))
  | 90 => some (fourth (.slotRest .threadOffset 12))
  -- The local-dynamic model has no code of its own.
  | 95 | 97 => some (upper (.slotPage .general 0x800))         -- TLS_LD_PC_HI20, TLS_GD_PC_HI20
  | 99 => some (whole .relative 4 .signed)        -- 32_PCREL
  | 103 => some (words .relative 22 [⟨2,20,5,0⟩]) -- PCREL20_S2
  | 109 => some (whole .relative 8 .wrap)         -- 64_PCREL
  | 110 =>                                        -- CALL36
    some {value := .branch, width := 8, fit := .signed, bits := 38, bias := 0x20000, scale := 4
          parts := [⟨18,20,5,0x20000⟩,⟨2,16,42,0⟩]}
  | 111 => some (upper (.slotPage .descriptor 0x800))          -- TLS_DESC_PC_HI20
  | 112 => some (lower (.slotLow .descriptor))
  | 113 => some (third (.slotRest .descriptor 8))
  | 114 => some (fourth (.slotRest .descriptor 12))
  | 121 => some (upper .threadOffset 0x800)       -- TLS_LE_HI20_R
  | 123 => some (lower .threadOffset)
  | 124 | 125 => some (words (.slotRelative .general) 22 [⟨2,20,5,0⟩])       -- TLS_LD_PCREL20_S2, TLS_GD_PCREL20_S2
  | 126 => some (words (.slotRelative .descriptor) 22 [⟨2,20,5,0⟩])
  | _ => none

/-- RELAX, TLS_LE_ADD_R and the last two instructions of a TLS descriptor. -/
def marker (code : Nat) : Bool := [100,119,120,122].contains code

end SystemLink.LoongArch
