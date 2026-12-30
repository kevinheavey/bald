import PeSectionPlacement

/-! Observations of merged sections. -/
open Aeneas Aeneas.Std Result bald_pe_section_placement
namespace RegroupCases

/-- Sections 0 and 2 merge into 1, 2 before 0. The numbers of the input sections, then the output section of each. -/
def merged : List Nat :=
  let row (i out : Std.U32) : bald_pe_write_types.InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64 := (⟨i,0#u32⟩,out,5#u64)
  match (merge.regroup .alone (.from [row 10#u32 0#u32,row 11#u32 0#u32,row 12#u32 1#u32,row 13#u32 2#u32] (by simp; scalar_tac))
    (.from [1#u32,1#u32,1#u32] (by simp; scalar_tac)) (.from [2#u32,1#u32,0#u32] (by simp; scalar_tac))).match with
  | .ok v => v.val.map (·.1.object.val) ++ v.val.map (·.2.1.val)
  | _ => []

def RegroupRank := merged
def RegroupOwn := merged

end RegroupCases
