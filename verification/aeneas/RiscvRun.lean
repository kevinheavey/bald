import CodeRun

/-! The RV64 instructions that a patch writes of its own, read from the fields of their words. -/
open CodeRun
namespace Riscv

def rd (w : BitVec 32) : Nat := (w.extractLsb' 7 5).toNat
def rs1 (w : BitVec 32) : Nat := (w.extractLsb' 15 5).toNat
def op (w : BitVec 32) : BitVec 7 := w.extractLsb' 0 7
def funct3 (w : BitVec 32) : BitVec 3 := w.extractLsb' 12 3
/-- The immediates of U-, I- and J-type instructions. -/
def immU (w : BitVec 32) : BitVec 64 := (w &&& ~~~0xfff#32).signExtend 64
def immI (w : BitVec 32) : BitVec 64 := (w.extractLsb' 20 12).signExtend 64
def immJ (w : BitVec 32) : BitVec 64 :=
  (w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ 0#1).signExtend 64

/-- Register zero reads as zero and ignores writes. -/
def readReg (m : Machine) (r : Nat) : BitVec 64 := if r = 0 then 0#64 else m.reg r
def writeReg (m : Machine) (r : Nat) (v : BitVec 64) : Nat → BitVec 64 := if r = 0 then m.reg else m.set r v

/-- One instruction, where `load` gives the doubleword at an address. -/
def step (load : BitVec 64 → BitVec 64) (w : BitVec 32) (m : Machine) : Option Machine :=
  if op w = 0x17#7 then some ⟨m.pc + 4#64,writeReg m (rd w) (m.pc + immU w)⟩ -- AUIPC
  else if op w = 0x6f#7 then some ⟨m.pc + immJ w,writeReg m (rd w) (m.pc + 4#64)⟩ -- JAL
  else if op w = 0x67#7 ∧ funct3 w = 0#3 then -- JALR
    some ⟨(readReg m (rs1 w) + immI w) &&& ~~~1#64,writeReg m (rd w) (m.pc + 4#64)⟩
  else if op w = 0x03#7 ∧ funct3 w = 3#3 then -- LD
    some ⟨m.pc + 4#64,writeReg m (rd w) (load (readReg m (rs1 w) + immI w))⟩
  else none

end Riscv
