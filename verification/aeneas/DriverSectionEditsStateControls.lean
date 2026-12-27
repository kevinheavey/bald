import DriverSectionEditsState

/-! Concrete projection witnesses. Foreign fields are unused, and the live
resolution has an absolute global. Toggle only the second input's GNU bit. -/
open Aeneas Aeneas.Std Result Control_bald_elf_section_edits
namespace bald_elf_section_edits.DriverSectionEditsState.Controls
open bald_resolve_types (Resolution Global)
open bald_input_types (ObjectFile)
open Mir

local instance : Foreign Unit := by constructor <;> exact Unit

private def blankFile : ObjectFile (σ := Unit) := by
  constructor
  all_goals first
    | exact 62#u16 | exact toStr "input.o" | exact () | exact false | exact none
    | exact Slice.new _ | exact Array.repeat 17#usize 0#u32
    | exact 0#u64 | exact 0#u32 | exact 0#usize

private def symbol : Global (σ := Unit) :=
  ⟨(), 3#u32, .Absolute 42#u64 0#u64 0#u8 false, 1#u8, 0#u8, 0#u8, 0#u8,
   .None, false, false, ()⟩

private def live : Resolution (σ := Unit) := by
  constructor
  all_goals first
    | exact alloc.vec.Vec.from [symbol] (by scalar_tac)
    | exact () | exact false | exact none | exact alloc.vec.Vec.new _ | exact 0#usize
    | exact ⟨alloc.vec.Vec.new _, none⟩ | exact .Resolved | exact ⟨[]⟩

private def obj (bits : Std.U16) := { blankFile with section_features := bits }

private def inputs (flags : Std.U16) : Slice (ObjectFile (σ := Unit)) :=
  Slice.from [obj 0#u16, obj flags] (by scalar_tac)

theorem nonempty :
    live.globals.val = [symbol] ∧ live.has_common = false ∧
    ClearGNU (inputs 2#u16) ∧
    discardCommon none live = some (.returned live) ∧
    checkReferences (some none) false false (inputs 2#u16) live = some (.returned live) := by
  have clear : ClearGNU (inputs 2#u16) := (clear_iff _).mpr (by decide +kernel)
  exact ⟨rfl, rfl, clear, (ordinary _ live false (.inr clear)).2⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem nested_control :
    ¬ ClearGNU (inputs 3#u16) ∧
    checkReferences (some none) false false (inputs 3#u16) live = none ∧
    checkReferences none false false (inputs 3#u16) live = some (.returned live) ∧
    checkReferences (some none) false true (inputs 3#u16) live = some (.returned live) := by
  have hit : ¬ ClearGNU (inputs 3#u16) := by rw [clear_iff]; decide +kernel
  exact ⟨hit, (excluded_path _ live hit).2, rfl, references_partial _ _⟩

/-- A write through the mutable argument in the successful return block
must invalidate the certificate even when the Ok assignment remains. -/
theorem reject_write :
    run fn_common (data_fn_common.withRow 103
      (⟨"(*_6).has_common", .use (.bool true)⟩ :: (data_fn_common.row? 103).getD []))
      "_6" 4 0 [("_3", .script none), ("_6", .live live)] = none := by
  rfl

/-- Even without a mutation to the live resolution, returning Err in
place of Ok must not pass. -/
theorem reject_error :
    run fn_common (data_fn_common.withRow 103
      [⟨"_7", .construct "()" none []⟩,
       ⟨"_0", .construct "core::result::Result<(), anyhow::Error>" (some 1) [.move "_7" .other]⟩])
      "_6" 4 0 [("_3", .script none), ("_6", .live live)] = none := by
  rfl

#print axioms reject_error
#print axioms nonempty
#print axioms nested_control
#print axioms reject_write
end bald_elf_section_edits.DriverSectionEditsState.Controls
