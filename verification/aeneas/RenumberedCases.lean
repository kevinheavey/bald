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

def none_ : std.collections.hash.set.HashSet Std.U16 := ⟨[]⟩

/-- The version `v` of the library `b`, with the number 2. -/
def required : imports.Requirements :=
  let v : imports.Version := ⟨0#u32,0#u16,2#u16,1#u32,.from [118#u8] (by simp; scalar_tac)⟩
  ⟨.from [⟨3#u32,.from [98#u8] (by simp; scalar_tac),.from [v] (by simp; scalar_tac)⟩] (by simp; scalar_tac),3#u16,false,none_⟩

/-- A name that `a` and `b` define binds to the first: the image then requires the version of `a` too, by a new number. -/
def RequiredLibrary : Option (Nat × Nat) :=
  let libraries : Slice (Slice Std.U8 × Std.U32) :=
    .from [(.from [97#u8] (by simp; scalar_tac),5#u32),(.from [98#u8] (by simp; scalar_tac),3#u32)] (by simp; scalar_tac)
  match (required.require 9#usize libraries (.from [118#u8] (by simp; scalar_tac)) (alloc.vec.Vec.new _)).match with
  | .ok (some i,after,_) => some (i.val,after.libraries.val.length)
  | _ => none

/-- A library stays with its only version. -/
def KeptVersion : Option Nat :=
  match (do
    let (_,used) ← std.collections.hash.set.HashSet.insert core.cmp.EqU16 none_ 2#u16
    required.keep used).match with
  | .ok after => some after.libraries.val.length
  | _ => none

/-- How far the second of two libraries is. -/
def NextLibrary : Option Nat :=
  let l := required.libraries.val
  match (imports.Requirements.encode { required with libraries := .from (l ++ l) (by simp [l,required]; scalar_tac) }).match with
  | .ok (bytes,_) => bytes.val[12]?.map (·.val)
  | _ => none

/-- A version that no strong import has. -/
def WeakVersion : Option (List Nat) :=
  match (required.weaken none_).match with
  | .ok after => some (after.libraries.val.flatMap fun l => l.versions.val.map (·.flags.val))
  | _ => none

end RenumberedCases
