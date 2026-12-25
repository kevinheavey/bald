import SystemExamplePlaces
import JoinWitness

/-! The link has slots for all of its relocations, since it has none. So it is one of those for which `JoinWitness` shows that the claims of all
stages can hold together. -/
namespace SystemExample
open LinkReference LinkEvaluate LinkShared.Run LinkReference.Equivalence SystemLink.Meaning SystemLink.Stages SystemLink.Stages.Slots
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
evaluated bare : Bool := (List.range 3).all fun f => (List.range 8).all fun n => fate.link.source.files[f]!.sections[n]!.relocs.isEmpty
evaluated here : Bool := grownAtoms.all fun a => a.data.relocs.isEmpty && decide (a.file < 3) && decide (a.data.index < 8)
theorem slotted : JoinWitness.Slotted files args := by
  intro p extra asked allowed
  cases JoinWitness.asks_one asked asks
  have gc : program.options.gc = false := by kernel_rfl
  have none_ : extra = [] := by
    unfold Selection.allows at allowed
    simpa [gc] using allowed
  subst none_
  refine ⟨{},fun _ _ => false,fun a mem _ n lt => ?_⟩
  have mem : a ∈ grownAtoms := by rw [← show (program.grown []).atoms = grownAtoms from grownAtoms_is]; exact mem
  have h := Array.all_eq_true_iff_forall_mem.mp (here_is.trans rfl : (grownAtoms.all fun a => a.data.relocs.isEmpty && decide (a.file < 3) && decide (a.data.index < 8)) = true) a mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have b := List.all_eq_true.mp (List.all_eq_true.mp (bare_is.trans rfl :
    ((List.range 3).all fun f => (List.range 8).all fun n => fate.link.source.files[f]!.sections[n]!.relocs.isEmpty) = true) a.file (List.mem_range.mpr h.1.2)) a.data.index (List.mem_range.mpr h.2)
  have none_ : (source (program.grown []) a).relocs.size = 0 := by
    unfold source
    dsimp only
    split
    · exact Array.size_eq_zero_iff.mpr (Array.isEmpty_iff.mp b)
    · exact Array.size_eq_zero_iff.mpr (Array.isEmpty_iff.mp h.1.1)
  omega
end SystemExample
