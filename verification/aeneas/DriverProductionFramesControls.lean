import DriverProductionFramesCollect
import FrameWitness

/-! Discharge the collector interface with the foreign calls of the
existing nonempty witness. Change only one target in a table containing
a dropped row, a merge and the first ordinary output. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open DriverProductionFramesCollect

namespace DriverProductionFramesControls

theorem links : Links FrameWitness.Modeled :=
  ⟨FrameWitness.output_linked,rfl,FrameWitness.serial,FrameWitness.boxes⟩

def rows (target : Std.U32) : Rows :=
  .from [.from [⟨0#u32,0#u64⟩,⟨2#u32,3#u64⟩] (by scalar_tac),
    .from [⟨0xffffffff#u32,0#u64⟩,⟨target,0#u64⟩] (by scalar_tac)] (by scalar_tac)

theorem scan (par : bald_par.Par) (target : Std.U32) :
    ∃ v, input_sections (σ := FrameWitness.Modeled) par (rows target) = ok v ∧
      v.val.map FrameOutput.place = if target = 1#u32 then [(1,1)] else [] := by
  have result : FrameOutput.places (rows target).val =
      if target = 1#u32 then [(1,1)] else [] := by
    by_cases h : target = 1#u32
    · subst target; simp [FrameOutput.places,rows,List.zipIdx,global_simps]
    · simp [FrameOutput.places,rows,List.zipIdx,bald_layout_placement.EH_FRAME_SEC,
        bald_layout_placement.PlacementTarget.EH_FRAME,h]
  rw [← result]
  exact FrameOutput.inputs links.output par _ (by simp [rows]) (by simp [rows])
    (by rw [result]; split <;> simp; scalar_tac)

theorem change_target (par : bald_par.Par) :
    input_sections (σ := FrameWitness.Modeled) par (rows 3#u32) = ok (.new _) ∧
    input_sections (σ := FrameWitness.Modeled) par (rows 1#u32) ≠ ok (.new _) := by
  obtain ⟨v,run,none⟩ := scan par 3#u32
  obtain ⟨w,other,one⟩ := scan par 1#u32
  rw [ite_eq_right (by decide),List.map_eq_nil_iff] at none
  rw [ite_eq_left rfl] at one
  rw [run,other]
  refine ⟨congrArg ok (alloc.vec.Vec.ext _ _ (by simp [none])),fun h => ?_⟩
  simp only [ok.injEq] at h
  rw [h] at one
  simp at one

theorem empty (par : bald_par.Par) (policy : bald_eh_frame_policy.Policy) :
    ∃ eh, collect_with_policy (σ := FrameWitness.Modeled) par () FrameWitness.files
      FrameWitness.names (rows 3#u32) policy = ok (.Ok eh) ∧ EmptyCollection eh :=
  collected links par () _ _ _ policy (change_target par).1 (by simp)

#print axioms links
#print axioms scan
#print axioms change_target
#print axioms empty
#print axioms FrameWitness.witness
end DriverProductionFramesControls
