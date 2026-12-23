import SystemLinkReloc

/-! The relocations of the Motorola 68000 family. Every field is whole, of four,
two or one bytes. -/
namespace SystemLink.M68k
open Rule

/-- The address of the GOT itself is asked for by its name, as if it were an
entry. This is added to the number of such a relocation. -/
def table : Nat := 0x10000

/-- Numbers come in threes, for the three widths. -/
private def group (code first : Nat) (value : Value) : Option Rule :=
  match code-first with
  | 0 => some (whole value 4 .wrap)
  | 1 => some (whole value 2 (if value == .address then .either else .signed))
  | 2 => some (whole value 1 (if value == .address then .either else .signed))
  | _ => none

def rule (code : Nat) : Option Rule :=
  if code == 0 then none
  else if code < 4 then group code 1 .address
  else if code < 7 then group code 4 .relative
  else if code < 10 then group code 7 (.slotRelative .address)     -- GOT32
  else if code < 13 then group code 10 (.slotOffset .address)      -- GOT32O
  else if code < 16 then group code 13 .branch                     -- PLT32
  else if code < 19 then group code 16 .branchFromTable            -- PLT32O
  else if code < 25 then none
  else if code < 28 then group code 25 (.slotOffset .general)      -- TLS_GD32
  else if code < 31 then group code 28 (.slotOffset .module)       -- TLS_LDM32
  else if code < 34 then group code 31 .templateOffset             -- TLS_LDO32
  else if code < 37 then group code 34 (.slotOffset .threadOffset) -- TLS_IE32
  else if code < 40 then group code 37 .threadOffset               -- TLS_LE32
  else if 0x10007 ≤ code && code < 0x1000a then group code 0x10007 .tableRelative
  else none

/-- Notes for the collection of virtual tables. -/
def marker (code : Nat) : Bool := code == 23 || code == 24

end SystemLink.M68k
