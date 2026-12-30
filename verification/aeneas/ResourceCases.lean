import PeResourceValues

/-! A tree of one type `A` with one name, 5, and one language, 1033, whose data are the bytes 7 and 8 in code page 1252.
Its three directories are at 0, 24 and 48, the data entry at 72 and the string at 88.
Then two resources that Bald merges. -/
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

def piece (typ language : Std.U32) (data : List Std.U8) (small : data.length ≤ Std.Usize.max) : merge.Piece := ⟨.Id typ,.Id 1#u32,language,.from data small,0#u32,0#usize⟩

/-- How many of two pieces are kept, and how many clash. -/
def pair (a b : merge.Piece) (gnu : Bool) : Option (Nat × Nat) :=
  match (merge.first_of_each (.from [a,b] (by simp; scalar_tac)) ⟨gnu,false⟩ (.from [0#usize,1#usize] (by simp; scalar_tac)) (alloc.vec.Vec.new _)).match with
  | .ok (kept,clashes) => some (kept.val.length,clashes.val.length)
  | _ => none

/-- A block whose first string has one unit. -/
def block (unit : Std.U8) : List Std.U8 := [1#u8,0#u8,unit,0#u8] ++ List.replicate 30 0#u8

/-- Two icons with one key. -/
def MergeClash := pair (piece 3#u32 9#u32 [1#u8] (by simp; scalar_tac)) (piece 3#u32 9#u32 [2#u8] (by simp; scalar_tac)) false
/-- An icon in two languages. -/
def MergeLanguage := pair (piece 3#u32 9#u32 [1#u8] (by simp; scalar_tac)) (piece 3#u32 7#u32 [2#u8] (by simp; scalar_tac)) false
/-- Two manifests with one language, which only the default one may have twice. -/
def MergeManifest := pair (piece 24#u32 9#u32 [1#u8] (by simp; scalar_tac)) (piece 24#u32 9#u32 [2#u8] (by simp; scalar_tac)) true
/-- Two different strings with one number. -/
def MergeString := pair (piece 6#u32 9#u32 (block 65#u8) (by simp [block]; scalar_tac)) (piece 6#u32 9#u32 (block 66#u8) (by simp [block]; scalar_tac)) true

/-- Numbers in the object for a tree of two bytes that has a relocation at 1. -/
def wrapped (machine : Std.U16) (places : List (Nat × Nat)) : Option (List Nat) :=
  match (object.wrap (.from [7#u8,8#u8] (by simp; scalar_tac)) (.from [1#usize] (by simp; scalar_tac)) machine 5#u32).match with
  | .ok (some out) => some (places.map fun (at_,n) => ((out.val.drop at_).take n).foldr (fun b rest => b.val + 256 * rest) 0)
  | _ => none

/-- The relocation of an i386 object: its place and type. -/
def ObjectType := wrapped 332#u16 [(62,4),(70,2)]
/-- Where an x64 object says that its relocations and symbols are. -/
def ObjectPlaces := wrapped 34404#u16 [(44,4),(8,4)]

/-- What the merge gets of two inputs with two resources and one. -/
def MergeGather : Option (List (Nat × Nat)) :=
  match (merge.gather (⟨⟨⟨fun _ i => ok (if i = 0#usize then 2#usize else 1#usize)⟩,fun _ i => ok (if i = 0#usize then 2#usize else 1#usize,())⟩,fun _ i => ok (if i = 0#usize then 2#usize else 1#usize)⟩ :
      core.ops.function.Fn Unit Std.Usize Std.Usize) (⟨⟨⟨fun _ x => ok x⟩,fun _ x => ok (x,())⟩,fun _ x => ok x⟩ : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
      2#usize 3#usize () ()).match with
  | .ok out => some (out.val.map fun x => (x.1.val,x.2.val))
  | _ => none

end ResourceCases
