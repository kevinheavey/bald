import ElfSectionEdits

/-! The actual file flag tested by the no-script discarded-reference scan. -/
open Aeneas Aeneas.Std Result
namespace bald_elf_section_edits.DriverSectionEditsState
open bald_section_class.features
open bald_input_types (ObjectFile)

theorem gnu_bit (flags : SectionFeatures) :
    SectionFeatures.has_excluded flags false = ok ((flags &&& 1#u16) != 0#u16) := by
  simp [SectionFeatures.has_excluded, GNU, lift, core.convert.num.FromU16U8.from]
  rfl

variable {σ : Type} [Foreign σ]

def excludedGNU (file : ObjectFile (σ := σ)) : Bool :=
  (file.section_features &&& 1#u16) != 0#u16

def ClearGNU (files : Slice (ObjectFile (σ := σ))) : Prop :=
  ∀ file ∈ files.val, file.section_features.val % 2 = 0

theorem clear_iff (files : Slice (ObjectFile (σ := σ))) :
    ClearGNU files ↔ files.val.any excludedGNU = false := by
  simp [ClearGNU, List.any_eq_false, excludedGNU]

#print axioms gnu_bit
#print axioms clear_iff
end bald_elf_section_edits.DriverSectionEditsState
