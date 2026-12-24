import ElfReplaceDynsym

/-! Of two old rows, the second stays an import and the first becomes the export after it. There may be a new import. -/
open Aeneas Aeneas.Std Result bald_elf_replace_dynsym
namespace RenumberedCases

def numbers (exported : Std.Usize) : Option (List Nat) :=
  let e : Entry := ⟨none,some 0#usize,⟨0#u32,0#u8,0#u8,0#u32,0#u64,0#u64⟩,0#u32⟩
  match (symbol_indices 2#usize 0#usize (.from [1#usize] (by simp; scalar_tac)) exported (.from [e] (by simp; scalar_tac))).match with
  | .ok (some v) => some (v.val.map (·.val))
  | _ => none

/-- Without a new import. -/
def ExportNumber := numbers 1#usize
/-- With one. -/
def ImportNumber := numbers 2#usize

end RenumberedCases
