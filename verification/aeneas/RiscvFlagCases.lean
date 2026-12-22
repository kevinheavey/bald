import RiscvEflags

/-! Flags of one and two inputs. -/
open Aeneas Aeneas.Std Result bald_riscv_eflags
namespace RiscvFlagCases

def merged {n : Std.Usize} (arch : bald_elf_types.Arch) (xs : Array Std.U32 n) : Option (Option Nat) :=
  match (combine (core.iter.traits.collect.IntoIteratorArray Std.U32 n) arch xs).match with
  | .ok (.Ok x) => some (some x.val)
  | .ok (.Err _) => some none
  | _ => none

def RiscvFloat := merged .Riscv64 (Array.make 2#usize [0#u32,2#u32])
def RiscvTso := merged .Riscv64 (Array.make 2#usize [0#u32,16#u32])
def RiscvBe32 := merged .Riscv32Be (Array.make 1#usize [32#u32])

end RiscvFlagCases
