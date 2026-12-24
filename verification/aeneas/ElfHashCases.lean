import ElfHash

/-! Hashes of the name `printf`, and the size of a table for 100 symbols. -/
open Aeneas Aeneas.Std Result
namespace ElfHashCases

private def printf : Slice Std.U8 := .from [112#u8,114#u8,105#u8,110#u8,116#u8,102#u8,0#u8,1#u8] (by simp; scalar_tac)

private def value (r : Result Std.U32) : Option Nat := match r.match with
  | .ok h => some h.val
  | _ => none

/-- The byte after the end of the name does not count. -/
def NameHash : Option Nat := value (bald_elf_hash.gnu_hash_cstr printf)

/-- The SysV hash of the name, and of all bytes. -/
def SysvName : Option Nat := value (bald_elf_hash.elf_hash_cstr printf)
def SysvWhole : Option Nat := value (bald_elf_hash.elf_hash printf)

/-- Buckets and filter words. -/
def HashShape : Option (Nat × Nat) := match (bald_elf_hash.GnuHashShape.new 100#u32 64#u32).match with
  | .ok s => some (s.nbucket.val,s.mask_words.val)
  | _ => none

end ElfHashCases
