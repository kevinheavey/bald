import BaldStage

/-! Shared projection for the parser and resolution catalogs. It mentions
only the fields on the existing stage object, with no parser world. -/
open Aeneas Aeneas.Std
namespace bald_input_parse.DriverRawGroups
variable {τ : Type} [bald_output_apply_types.Foreign τ]

structure Guards (u : BaldStage.Parsed τ) : Prop where
  sections : ∀ x ∈ u.file.sections.val, x.sh_type.val ≠ 17 ∧ x.sh_flags.val.testBit 31 = false
  groups : u.file.comdat_groups.val = []
  order : u.file.comdat_order.val = []
  offsets : u.file.comdat_offsets.val = List.replicate 17 0#u32

structure Batch (us : List (BaldStage.Parsed τ)) : Prop where
  few : us.length ≤ Std.U32.max
  each : ∀ u ∈ us, Guards u

/-- Include short group headers too. The filter in Indexed alone would
not exclude them. -/
theorem Guards.reference {u : BaldStage.Parsed τ} {b f} (h : Guards u)
    (reads : BaldStage.ReadsTables u b f) :
    ∀ s ∈ f.sections.toList, s.kind ≠ 17 ∧ s.flags.testBit 31 = false := by
  intro s mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have left : i < u.file.sections.val.length := by rwa [reads.sections.length_eq]
  have row := (List.forall₂_iff_get.mp reads.sections).2 i left lt
  simp only [List.get_eq_getElem] at row
  rw [← row.kind,← row.flags]
  exact h.sections _ (List.getElem_mem left)

#print axioms Guards.reference
end bald_input_parse.DriverRawGroups
