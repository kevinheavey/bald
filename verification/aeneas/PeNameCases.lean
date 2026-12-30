import PeSectionOrder

/-! Observations of the order of section names. -/
open Aeneas Aeneas.Std Result bald_pe_section_order
namespace PeNameCases

/-- `.text$_Za` has one byte more than a key. -/
def longer : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8,36#u8,95#u8,90#u8,97#u8] (by simp; scalar_tac)

def NameWhole : Option (List Nat) := match (do let key ← name_key longer; beyond key longer : Result (Slice Std.U8)).match with
  | .ok s => some (s.val.map (·.val))
  | _ => none

private def byte (b : Std.U8) : Slice Std.U8 := .from [b] (by simp; scalar_tac)

/-- The key of the import `3` of the DLL `2` in the archive `1`. -/
def ImportKeyRole : Option (List Nat) := match (import_key.import_key (byte 1#u8) (byte 2#u8) 1#u8 (byte 3#u8)).match with
  | .ok k => some (k.val.map fun b => b.val)
  | _ => none
def ImportKeyDll := ImportKeyRole

/-- The names of four sections. -/
def names : bald_pe_write_types.InputSectionRef → Slice Std.U8 := fun i =>
  if i.object = 0#u32 then .from [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,67#u8,65#u8,66#u8] (by simp; scalar_tac)
  else if i.object = 1#u32 then .from [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,67#u8,65#u8] (by simp; scalar_tac)
  else .from [46#u8,105#u8,100#u8,97#u8,116#u8,97#u8,36#u8,52#u8] (by simp; scalar_tac)

def named : core.ops.function.Fn Unit bald_pe_write_types.InputSectionRef (Slice Std.U8) := ⟨⟨⟨fun _ i => ok (names i)⟩,fun f i => ok (names i,f)⟩,fun _ i => ok (names i)⟩

/-- `.CRT$XCAB` and `.CRT$XCA`, which share a key, and two of `.idata$4` whose objects have the ranks 9 and 8, all in one output section. -/
def sorted : List Nat :=
  match (do
    let crt ← name_key (names ⟨0#u32,0#u32⟩)
    let imports ← name_key (names ⟨2#u32,0#u32⟩)
    let rows : Slice (bald_pe_write_types.InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) :=
      .from [(⟨0#u32,0#u32⟩,0#u32,crt),(⟨1#u32,0#u32⟩,0#u32,crt),(⟨2#u32,0#u32⟩,0#u32,imports),(⟨3#u32,0#u32⟩,0#u32,imports)] (by simp; scalar_tac)
    sort_groups named .alone rows (.from [crt] (by simp; scalar_tac)) (.from [0#usize,0#usize,9#usize,8#usize] (by simp; scalar_tac)) ()).match with
  | .ok r => r.val.map (·.1.object.val)
  | _ => []

def GroupLong := sorted
def GroupRank := sorted
def GroupEither := sorted

private def vec (b : Std.U8) : alloc.vec.Vec Std.U8 := .from [b] (by simp; scalar_tac)

/-- A library with the head `1`, whose DLL ends at `2`, and the symbol `3` of a late DLL with the head `4`. -/
private def heads : import_role.Names := ⟨⟨[vec 1#u8]⟩,⟨[(vec 2#u8,vec 1#u8)]⟩,⟨[(vec 3#u8,vec 4#u8)]⟩⟩

/-- The DLL and the place of an object with these symbols. -/
private def role (leads wanted defined : List Std.U8) : List Nat :=
  let all := fun (l : List Std.U8) => (.from ((l.map byte).take 9) (by simp only [List.length_take]; scalar_tac) : Slice (Slice Std.U8))
  match (import_role.role heads (all leads) (all wanted) (all defined)).match with
  | .ok (some (dll,n)) => dll.val.map (·.val) ++ [n.val]
  | _ => []

/-- An import, an import of a late DLL, and the end of a DLL. -/
def places := [role [1#u8] [] [],role [] [3#u8] [],role [] [7#u8] [5#u8,2#u8],role [7#u8] [] [1#u8]]
def RoleTail := places
def RoleLate := places

/-- The numbers of an object without a key, the end and an import of the DLL `2`, and the end of the DLL `1`. -/
def numbers : List Nat :=
  match (import_role.ranks .alone (.from [none,some (vec 2#u8),some (vec 2#u8),some (vec 1#u8)] (by simp; scalar_tac))
    (.from [1#u8,2#u8,1#u8,2#u8] (by simp; scalar_tac))).match with
  | .ok v => v.val.map (·.val)
  | _ => []
def RankSorted := numbers
def RankNone := numbers
def RankApart := numbers

private def ranked : core.ops.function.Fn Unit bald_pe_write_types.InputSectionRef Std.Usize :=
  let of (i : bald_pe_write_types.InputSectionRef) : Std.Usize := if i.section = 0#u32 then 1#usize else 0#usize
  ⟨⟨⟨fun _ i => ok (of i)⟩,fun f i => ok (of i,f)⟩,fun _ i => ok (of i)⟩

/-- The second of two sections of one name has the lower rank, and a third is of another output section. -/
def RankRun : List Nat :=
  match (rank_within_names named ranked (.from [(⟨2#u32,0#u32⟩,0#u32,0#u64),(⟨2#u32,1#u32⟩,0#u32,0#u64),(⟨2#u32,2#u32⟩,1#u32,0#u64)] (by simp; scalar_tac)) () ()).match with
  | .ok r => r.val.map (·.1.section.val)
  | _ => []

end PeNameCases
