import RiscvEncoding

/-! One bit of each scattered field, and displacements at the reach limits. -/
open Aeneas Aeneas.Std Result bald_riscv_encoding
namespace RiscvCases

def value (r : Result Std.U32) : Option Nat :=
  match r.match with
  | .ok x => some x.val
  | _ => none

def flag (r : Result Bool) : Option Bool :=
  match r.match with
  | .ok x => some x
  | _ => none

def ELF3 := value (set_branch 0#u32 0x800#i64)
def JalBit := value (set_jal 0#u32 0x800#i64)
def RvcBranchBit := value (set_rvc_branch 0#u32 32#i64)
def RvcJumpBit := value (set_rvc_jump 0#u32 32#i64)
def BranchEven := flag (fits_branch 1#i64 12#u32)
def PairCarry := value (patch_hi20 0#u32 0x800#i64)
def StubEnd := flag (stubs_reach 0x80000800#u64 0#u64 2#u64)

end RiscvCases
