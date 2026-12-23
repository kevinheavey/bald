import InputElf32

/-! Records at the edge of what ELF32 holds. -/
open Aeneas Aeneas.Std Result
open bald_input_elf32
namespace SymbolRecordsCases

private def narrowed (info : Std.U8) (value : Std.U64) : Option Nat :=
  match (bald_elf_abi.Sym32.Insts.CoreConvertTryFromShared0SymElf32RangeError.try_from ⟨1#u32,info,0#u8,1#u16,value,8#u64⟩).match with
  | .ok (.Ok r) => some r.st_value.val
  | _ => none

/-- The offset -1 of a thread-local symbol and the same bits as an object's address. -/
def SymbolTls : Option Nat × Option Nat := (narrowed 6#u8 18446744073709551615#u64,narrowed 1#u8 18446744073709551615#u64)

/-- The name offset, value, size and section of a record with bytes 0 to 15. -/
def SymbolFields : Option (List Nat) :=
  match (widened false (Array.make 16#usize [0#u8,1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8,9#u8,10#u8,11#u8,12#u8,13#u8,14#u8,15#u8])).match with
  | .ok (.Ok s) => some [s.st_name.val,s.st_value.val,s.st_size.val,s.st_shndx.val]
  | _ => none

end SymbolRecordsCases
