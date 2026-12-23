import CodeRun

/-! The A64 instructions that a patch writes of its own, read from the fields of their words. -/
open CodeRun
namespace A64

def rd (w : BitVec 32) : Nat := (w.extractLsb' 0 5).toNat
def rn (w : BitVec 32) : Nat := (w.extractLsb' 5 5).toNat
/-- The displacement of ADRP in bytes, the unsigned immediate of a load or an add, and the displacement of a branch. -/
def pages (w : BitVec 32) : BitVec 64 := (w.extractLsb' 5 19 ++ w.extractLsb' 29 2 ++ 0#12).signExtend 64
def imm12 (w : BitVec 32) : BitVec 64 := (w.extractLsb' 10 12).setWidth 64
def imm26 (w : BitVec 32) : BitVec 64 := (w.extractLsb' 0 26 ++ 0#2).signExtend 64
/-- The page of an address. -/
def page (a : BitVec 64) : BitVec 64 := a &&& ~~~0xfff#64

/-- One instruction, where `load` gives the doubleword at an address. Register 31 is not modeled. -/
def step (load : BitVec 64 → BitVec 64) (w : BitVec 32) (m : Machine) : Option Machine :=
  if w = 0xd503245f#32 then some ⟨m.pc + 4#64,m.reg⟩ -- BTI c
  else if w.extractLsb' 26 6 = 0b000101#6 then some ⟨m.pc + imm26 w,m.reg⟩ -- B
  else if w &&& 0xfffffc1f#32 = 0xd61f0000#32 ∧ rn w ≠ 31 then some ⟨m.reg (rn w),m.reg⟩ -- BR
  else if rd w = 31 then none
  else if w &&& 0x9f000000#32 = 0x90000000#32 then -- ADRP
    some ⟨m.pc + 4#64,m.set (rd w) (page m.pc + pages w)⟩
  else if rn w = 31 then none
  else if w.extractLsb' 22 10 = 0b1111100101#10 then -- LDR (unsigned offset, 64-bit)
    some ⟨m.pc + 4#64,m.set (rd w) (load (m.reg (rn w) + imm12 w <<< 3))⟩
  else if w.extractLsb' 22 10 = 0b1001000100#10 then -- ADD (immediate, 64-bit)
    some ⟨m.pc + 4#64,m.set (rd w) (m.reg (rn w) + imm12 w)⟩
  else none

end A64
