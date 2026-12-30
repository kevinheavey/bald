import KeptSections

/-! **An object with 66 sections.** Sections 1, 3 and 65 have a place, and the linker has thrown out the second of them. -/
open Aeneas Aeneas.Std Result bald_pe_placements KeptSections LowestBit
open bald_pe_write_plan (Placement)
namespace KeptExample

def here (off : Std.U64) (d : bald_pe_write_plan.Disposition) : Placement := ⟨0#u32,1#u32,off,d,false,false⟩
def object : Placements :=
  ⟨⟨.from [(10#u64,0#u32),(2#u64,2#u32)] (by simp; scalar_tac),66#usize⟩,.from [here 0#u64 .Retained,here 16#u64 .Discarded,here 32#u64 .Retained] (by simp; scalar_tac),alloc.vec.Vec.new _⟩

theorem places : sections object.slots.blocks.val = [1,3,65] := by
  have a : ones 10 = [1,3] := by decide
  have b : ones 2 = [1] := by decide
  show sections [(10#u64,0#u32),(2#u64,2#u32)] = _
  simp [sections,a,b]

/-- **`KeptSections.kept_gives` of this object:** sections 1 and 65. -/
theorem two_kept : ∃ (it : _) (pairs : List (Std.Usize × Placement)), object.kept = ok it ∧ pairs.map (fun x => (x.1.val,x.2)) = [(1,here 0#u64 .Retained),(65,here 32#u64 .Retained)] := by
  obtain ⟨it,pairs,run,_,all⟩ := kept_gives object (by simp [object]; scalar_tac)
  refine ⟨it,pairs,run,all.trans ?_⟩
  rw [places]
  show List.filter _ [(1,here 0#u64 .Retained),(3,here 16#u64 .Discarded),(65,here 32#u64 .Retained)] = _
  simp [here]

#print axioms two_kept
end KeptExample
