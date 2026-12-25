import LayoutSectionOverlap
import Straight

/-! **Sections keep their addresses.** After the address stage the driver calls `make_room` and `check_sections` with the sections and segments. They may change
them for `--execute-only`, for an incremental link and in 32-bit images, but not in an ordinary x86-64 link. -/
open Aeneas Aeneas.Std Result bald_layout_section_overlap
namespace Addressed
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Without those options `make_room` changes nothing, and the file ends where it did. -/
theorem room_kept (segments : Slice bald_layout_placement.Segment) (outsecs : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (order : Slice bald_layout_merge_types.OutputSectionId) (finish : Std.U64) :
    make_room none (false,false) segments outsecs order finish = ok (finish,segments,outsecs) := by
  simp [make_room]

/-- Whatever `check_sections` finds, it leaves the sections of an x86-64 image as they are. -/
theorem check_kept (diagnostics) (outsecs outsecs' : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (order : Slice bald_layout_merge_types.OutputSectionId) (check : Bool) (kind : Bool × Bool × Bool) (script) (r)
    (run : check_sections diagnostics outsecs order (check,.X86_64) kind script = ok (r,outsecs')) : outsecs' = outsecs := by
  have got {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : m >>= f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
    cases m <;> simp_all
  have same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h
  have wide : bald_elf_types.Arch.is_32bit .X86_64 = ok false := by simp [bald_elf_types.Arch.is_32bit]
  obtain ⟨b,is,run⟩ := got run
  obtain rfl : false = b := same (wide.symm.trans is)
  obtain ⟨x,-,run⟩ := got run
  obtain ⟨c,-,run⟩ := got run
  rcases c with c | c
  · by_cases on : check = true
    · subst on
      obtain ⟨y,-,run⟩ := got run
      rcases y with y | y
      · exact (congrArg Prod.snd (same run)).symm
      · obtain ⟨z,-,run⟩ := got run
        exact (congrArg Prod.snd (same run)).symm
    · obtain rfl : check = false := by simpa using on
      exact (congrArg Prod.snd (same run)).symm
  · obtain ⟨z,-,run⟩ := got run
    exact (congrArg Prod.snd (same run)).symm

#print axioms room_kept
#print axioms check_kept
end Addressed
