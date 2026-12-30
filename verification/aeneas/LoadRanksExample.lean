import LoadRanks
import LoadRanksCases

/-! The objects of `LoadRanksCases`: inputs 4 and 2 load in one visit, 4 first, and input 1 in the second pass over their archive. -/
open Aeneas Aeneas.Std Result bald_resolve_load_order
namespace LoadRanksExample
open LoadRanks LoadRanksCases

private def live : Slice Bool := list [true,true,true,true,true]
private def extracted : Slice Std.Usize := list [4#usize,2#usize,1#usize]

/-- **Input 4 comes before input 2, and both before input 1**, as GNU ld loads them. -/
theorem in_turn : ∃ out : alloc.vec.Vec Std.U32, ranks live extracted (some visits) none = ok (.Ok out) ∧
    at_ out.val 4 < at_ out.val 2 ∧ at_ out.val 2 < at_ out.val 1 := by
  obtain ⟨out,run,_,_,_,sooner⟩ := ranks_exact live extracted visits (by decide) rfl (by decide) (by decide)
  exact ⟨out,run,sooner 4 2 rfl rfl ⟨_,_,rfl,rfl,by decide⟩,sooner 2 1 rfl rfl ⟨_,_,rfl,rfl,by decide⟩⟩

#print axioms in_turn
end LoadRanksExample
