import SectionPins

/-! `.init_array` is one of the names that a link with --gc-sections keeps. -/
open Aeneas Aeneas.Std Result bald_section_class
open LinkReserved (ascii)
namespace SectionPinsExample
open SectionPins

def array : Slice Std.U8 := .from [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8] (by simp; scalar_tac)
def header : bald_elf_abi.Shdr := ⟨0#u32,14#u32,3#u64,0#u64,0#u64,8#u64,0#u32,0#u32,8#u64,8#u64⟩

theorem example_pinned : is_pinned array header = ok true ∧ LinkReference.Spared.keepName (ascii ".init_array") = true := by
  have name_ : kept (ascii ".init_array") = true := covers_name _ (.inl (by decide +kernel))
  exact ⟨noted array header (by decide +kernel),within_name _ name_⟩

#print axioms example_pinned
end SectionPinsExample
