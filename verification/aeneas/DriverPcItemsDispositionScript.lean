import DriverPcItemsDisposition
import Control_bald_layout_input_placement

/-! No script. The outer Option records success of the control check.
The inner Option retains the variant of the script placement. Only the
empty case is accepted, so no payload is needed. External operations are
Option.map, is_none_or and is_none on None. No claim closure runs. -/
open Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_input_placement Control_bald_layout_bin_classify
namespace DriverPcItems
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def noClaims : Option (Option Unit) := do
  let b : GuardBody := ⟨fn_claims, data_fn_claims⟩
  b.finish 0 [
    ⟨"_3", .use (.copy "_1" .other)⟩, ⟨"_5", .other "&(*_2)"⟩,
    ⟨"_4", .construct "bald_layout_input_placement::claims::{closure}<'41, '42, '43, '44, '45, '46, '47, '48>"
      none [.move "_5" .other]⟩,
    ⟨"_0", .call "core::option::{core::option::Option<T>}::map" [.move "_3" .other, .move "_4" .other]⟩]
  return none

private def placeWithout (claims : Option Unit) : Option (Option Unit) := do
  let b : GuardBody := ⟨fn_place, data_fn_place⟩
  let key := if claims.isSome then "core::option::Option::Some" else "core::option::Option::None"
  let p ← b.pick 0 [] (.variant "(*_1)") key
  b.finish p [
    ⟨"_5", .construct "core::option::Option<bald_script_sections::Place<'236>>" (some 0) []⟩,
    ⟨"_0", .construct "core::result::Result<core::option::Option<bald_script_sections::Place<'237>>, anyhow::Error>"
      (some 0) [.move "_5" .other]⟩]
  return none

/-- Follow the script_placement wrapper, carrying the original claims,
object, index and input name into place. -/
def scriptPlacement : Option (Option Unit) := do
  let b : GuardBody := ⟨fn_placement, data_fn_placement⟩
  b.finish 0 [
    ⟨"_5", .other "&two-phase-mut (*_1)"⟩, ⟨"_6", .other "&(*_2)"⟩,
    ⟨"_7", .use (.copy "_3" .usize)⟩,
    ⟨"_8", .other "&(*_4) with_metadata(read _4.metadata)"⟩,
    ⟨"_0", .call "bald_layout_input_placement::place"
      [.move "_5" .other, .move "_6" .other, .move "_7" .usize, .move "_8" .other]⟩]
  placeWithout (← noClaims)

/-- uses_default_init_priority sees the very placement returned above. -/
def defaultPriority : Option Bool := do
  let placed ← scriptPlacement
  let b : GuardBody := ⟨fn_defaultPriority, data_fn_defaultPriority⟩
  let p ← b.jump 0 [
    ⟨"_4", .use (.copy "_1" .other)⟩,
    ⟨"_5", .construct "bald_layout_bin_classify::uses_default_init_priority::{closure}<'24, '25, '26>"
      none []⟩,
    ⟨"_3", .call "core::option::{core::option::Option<T>}::is_none_or" [.move "_4" .other, .move "_5" .other]⟩]
  let q ← b.branch p [] "_3" true
  let r ← b.jump q [
    ⟨"_6", .other "&_2"⟩,
    ⟨"_0", .call "core::option::{core::option::Option<T>}::is_none" [.move "_6" .other]⟩]
  b.finish r []
  return placed.isNone

theorem noScript : scriptPlacement = some none ∧ defaultPriority = some true := by
  decide +kernel

theorem needsEmptyClaims : placeWithout (some ()) = none := by
  decide +kernel

#print axioms noScript
#print axioms needsEmptyClaims
end DriverPcItems
