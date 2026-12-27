import DriverPostEditFrame

/-! Cut at the successor selected by replayed, or at FromResidual.
Success here describes the returned Rust Result.
Both apply call sites have already returned at this boundary. -/
namespace DriverPostEdit
open Aeneas.Control Control_bald_elf_finish
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def entryView (success replayed : Bool) : View Nat where
  entry := 504
  emit pc _ := [pc]
  stop pc := pc == 1801 || pc == 509 || pc == 520
  onEdge pc edge := match pc, edge with
    | _, .jump => some []
    | 505, .arm tag =>
      if tag == (if success then "core::ops::control_flow::ControlFlow::Continue"
                  else "core::ops::control_flow::ControlFlow::Break") then some [] else none
    | 508, .arm "core::option::Option::Some" => if replayed then some [] else none
    | 508, .other => if replayed then none else some []
    | _, _ => none

theorem entry_paths (success replayed : Bool) :
    traces fn_postEdit (entryView success replayed) 8 = some [
      if success then [504,505,506,507,508,if replayed then 509 else 520]
      else [504,505,1801]] := by
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  cases success <;> cases replayed <;> rfl

/-- The next caller update is to a field of the new options. No claim
that these options stay byte-identical through later preparation. -/
theorem next_use :
    [660,661,662].map block = [
      some ⟨[.assign (localName 1094) "&(*_2)", .call (localName 1093)
        ("bald_input_load::{bald_input_load::InputContext<'a>}::storage<'13331, '13335>(move " ++ localName 1094 ++ ")")], .jump 661⟩,
      some ⟨[.assign (localName 1092) ("&(*" ++ localName 1093 ++ ")"), .call (localName 1091)
        ("bald_input_storage::{bald_input_storage::LinkStorage}::name_classes_current<'13343>(move " ++ localName 1092 ++ ")")], .jump 662⟩,
      some ⟨[.assign (localName 978 ++ ".symbols.parsed_version_classes") ("move " ++ localName 1091),
        .assign (localName 1096) ("copy " ++ elf ++ "output_kind"),
        .call (localName 1095) (kindTest ++ "(move " ++ localName 1096 ++ ")")], .jump 663⟩] := by
  unfold block
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  rfl

#print axioms entry_paths
#print axioms next_use
end DriverPostEdit
