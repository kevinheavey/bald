import PeResourceValues

/-! A tree of one type `A` with one name, 5, and one language, 1033, whose data are the bytes 7 and 8 in code page 1252.
Its three directories are at 0, 24 and 48, the data entry at 72 and the string at 88. -/
open Aeneas Aeneas.Std Result bald_pe_resource_values
namespace ResourceCases

def leaf : tree.Leaf := ⟨1033#u32,.from [7#u8,8#u8] (by simp; scalar_tac),1252#u32,0#usize⟩
def named : tree.Named := ⟨.Id 5#u32,0#usize,⟨.from [leaf] (by simp; scalar_tac)⟩⟩
def typed : tree.Typed := ⟨.String ⟨.from [65#u16] (by simp; scalar_tac)⟩,0#usize,⟨.from [named] (by simp; scalar_tac)⟩⟩

/-- The numbers at these places in the tree, `(place, bytes)` each. -/
def read (places : List (Nat × Nat)) : Option (List Nat) :=
  match (tree.write (.from [typed] (by simp; scalar_tac)) false).match with
  | .ok (some (out,_)) => some (places.map fun (at_,n) => ((out.val.drop at_).take n).foldr (fun b rest => b.val + 256 * rest) 0)
  | _ => none

/-- The entry of the type. -/
def ResourceText := read [(16,4),(20,4),(88,2),(90,2)]
/-- The counts of the root, which has one string. -/
def ResourceCount := read [(12,2),(14,2)]
/-- LLD writes no code page. -/
def ResourcePage := read [(72,4),(76,4),(80,4),(96,2)]

end ResourceCases
