import GnuPropertyFold

/-! Observations of the merge of an AND property. -/
open Aeneas Aeneas.Std Result bald_gnu_property_fold
namespace PropertyFoldCases

/-- The bits that remain in a link of so many files. File 0 has both, and the notes are pairs of a file and its bits. -/
def kept (files : Std.Usize) (notes : List (Std.U32 × Std.U32)) : Option Nat :=
  let merged : Result Std.U32 := do
    let first ← Shared.new 0#u32 3#u32
    let last ← notes.foldlM (fun s x => s.add x.1 x.2) first
    last.finish files
  match merged.match with
  | .ok v => some v.val
  | _ => none

/-- The second file has two notes, one for each bit. -/
def PropertyFoldNotes : Option Nat := kept 2#usize [(1#u32,1#u32),(1#u32,2#u32)]
/-- The second of three files has only the first bit. -/
def PropertyFoldFiles : Option Nat := kept 3#usize [(1#u32,1#u32),(2#u32,3#u32)]
/-- One of three files has no note. -/
def PropertyFoldMissing : Option Nat := kept 3#usize [(1#u32,3#u32)]
/-- A file with two notes counts once. -/
def PropertyFoldCount : Option Nat := kept 2#usize [(0#u32,1#u32)]

end PropertyFoldCases
