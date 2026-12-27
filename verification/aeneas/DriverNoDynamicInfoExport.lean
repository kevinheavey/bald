import DriverNoDynamicInfoRoute

/-! Negative control on the second decision. Even when --as-needed leaves
no library, force_dynamic prevents late localization. This describes the
normal continuation if selection and configuration return successfully. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Boolean Data Control_bald_layout_dyn
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def required := project bool_fn_shape {metadataRegion with
  stop := fun pc => if pc == 57 then some (.place "_115") else none }

def enabled := project bool_fn_shape {
  entry := 147
  inputs := [("_18",.input "lld"),("_115",.input "required")]
  external := fun _ w => match w.value with
    | .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_335" .other] =>
      some (.input "unused")
    | _ => none
  stop := fun pc => match pc with
    | 151 => some (.value false)
    | 161 => some (.value true)
    | _ => none }

def afterExport (e : String → Bool) (unused : Bool) : Option Bool := do
  let f ← observed forceTree e
  let need ← observed required (fun k => k == "force" && f)
  observed enabled fun
    | "unused" => unused
    | "required" => need
    | _ => false

theorem staticEnabled (j : Command.Job) (fixed : j.fixed = true) (unused : Bool) :
    let changed := {j with loading.exportDynamic := true}
    changed.fixed = true ∧ afterExport (switches .exec changed.loading false true (fun _ => false))
      unused = some true := by
  refine ⟨fixed,?_⟩
  unfold afterExport
  rw [(flags _).1]
  change (do
    let need ← observed required (fun k => k == "force" && true)
    observed enabled fun
      | "unused" => unused
      | "required" => need
      | _ => false) = some true
  cases unused <;> decide +kernel

open private Control_bald_layout_dyn.blocks0_27 from Control_bald_layout_dyn

theorem enabledArm :
    at? data_fn_shape 147 "_335" = some (.other "&_281.needed_off") ∧
    at? data_fn_shape 161 "_120" =
      some (.construct "bald_layout_dyn::DynamicMetadataState" (some 1) [.move "_354" .other]) ∧
    variant fn_intoInfo 0 "_1" "bald_layout_dyn::DynamicMetadataState::Enabled" = some 2 ∧
    at? data_fn_intoInfo 2 "_0" =
      some (.construct "core::option::Option<bald_layout_types::DynamicMetadata>" (some 1) [.move "_3" .other]) ∧
    variant Control_bald_layout_dyn.blocks0_27 1 (localName "_747" "_742")
      "core::option::Option::Some" = some 434 ∧
    at? data_fn_shape 454 (localName "_797" "_791") =
      some (.construct "core::option::Option<bald_layout_types::DynInfo>" (some 1)
        [.move (localName "_798" "_792") .other]) ∧
    field data_fn_shape 455 (localName "_746" "_741") 0 = some (.move (localName "_797" "_791") .other) := by
  decide +kernel

#print axioms staticEnabled
#print axioms enabledArm
end LinkReference.Equivalence.DriverNoDynamicInfo
