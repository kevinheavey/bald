import ElfLoongarch

/-! A page carry and flags of two inputs. -/
open Aeneas Aeneas.Std Result bald_elf_loongarch
namespace LoongCases

def merged (a b : Std.U32) : Option (Option Nat) :=
  match (merge_eflags (core.iter.traits.collect.IntoIteratorArray Std.U32 2#usize)
      (Array.make 2#usize [a,b])).match with
  | .ok (.Ok x) => some (some x.val)
  | .ok (.Err _) => some none
  | _ => none

def ELF9 := merged 0x40#u32 3#u32
def LoongAbi := merged 1#u32 2#u32
def LoongCarry : Option Nat :=
  match (hi20 0x800#u64 0#u64).match with
  | .ok x => some x.val
  | _ => none

end LoongCases
