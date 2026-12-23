import ElfReplaceEh

/-! The first FDE is for address 9, the second for address 5. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhHeaderSortCases

private def fde (start begin : Std.Usize) : Fde := ⟨start,start,0#usize,begin,4#usize,2#u8,none⟩

private def frames : Frames where
  data := (Array.make 6#usize [9#u8,0#u8,5#u8,0#u8,1#u8,0#u8]).to_slice
  cies := ⟨[]⟩
  fdes := .from [fde 0#usize 0#usize,fde 8#usize 2#usize] (by simp; scalar_tac)
  «end» := 16#usize

/-- The rows of the table, after the header's twelve bytes. -/
def HeaderRows : Option (List Nat) :=
  match (header .alone frames 100#u64 0#u64).match with
  | .ok (some out) => some ((out.val.drop 12).map (·.val))
  | _ => none

end EhHeaderSortCases
