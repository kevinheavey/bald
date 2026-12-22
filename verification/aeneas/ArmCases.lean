import ElfArmPc

/-! One value of each split or rotated field, and one group. -/
open Aeneas Aeneas.Std Result bald_elf_arm_pc
namespace ArmCases

def value (r : Result Std.U32) : Option Nat :=
  match r.match with
  | .ok x => some x.val
  | _ => none

def ArmAdrBit := value (PcField.encode .ThumbAdr 0#u32 false 0x800#u32)
def ArmRotation := value (PcField.encode .ArmAlu 0#u32 false 0x100#u32)
def ArmKeep := value (PcField.encode .ArmLdrs 0xd0#u32 false 0#u32)
def ArmPc8Bias : Option Int :=
  match (PcField.read .ThumbPc8 0x4aff#u32).match with
  | .ok x => some x.val
  | _ => none
def ArmGroupByte := value (group_residual 1#u32 0xffffffff#u32)

end ArmCases
