import ElfReplaceDynsym

/-! Of two old rows, the second stays an import and the first becomes the export after it. There may be a new import.
The hash table has two buckets with two symbols each. -/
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

/-- The words of the table for the hashes 2, 4, 3 and 5, from its buckets on. -/
def table : Option (List Nat) :=
  match (hash.Shape.build ⟨2#u32,1#u32,1#u32,6#u32⟩ (.from [2#u32,4#u32,3#u32,5#u32] (by simp; scalar_tac))).match with
  | .ok v => some ((List.range 6).map fun i => (v.val[24+4*i]?.map (·.val)).getD 0)
  | _ => none

/-- The first symbol of each bucket. -/
def HashBucket := table.map (·.take 2)
/-- The hashes, with the ends of the buckets. -/
def HashChain := table.map (·.drop 2)

/-- The version of a name that the patch adds. -/
def NewVersion : Option (List Nat) :=
  let e : Entry := ⟨none,none,⟨0#u32,0#u8,0#u8,0#u32,0#u64,0#u64⟩,0#u32⟩
  match (symbol_versions (.from [] (by simp)) (.from [] (by simp)) (.from [] (by simp)) (.from [e] (by simp; scalar_tac))).match with
  | .ok v => some (v.val.flatMap fun a => a.val.map (·.val))
  | _ => none

end RenumberedCases
