import DriverNoDynamicInfoOptions
import Control_bald_layout_assign_sections
import Control_bald_layout_assign_finish

/-! Slice from the fast branch to the Layout constructor. The outer option
means the observation is defined. The inner option forgets the DynInfo
payload. We follow the named moves across normal phase boundaries, assuming
the intervening calls return and preserve the observed discriminants. This
is not an alias analysis or a proof that layout succeeds. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Data Boolean Control_bald_layout_dyn
open Control_bald_layout_assign_sections Control_bald_layout_assign_finish
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def moved (t : Table) (pc : Nat) (dst src : String) :=
  at? t pc dst == some (.use (.move src .other))

def checkedNames := moved data_fn_shape 432 "_748" "_120"

def localName (a b : String) := if checkedNames then a else b

/- The match in into_metadata, followed by the caller's match on Option.
Block 433 is entry 1 of the generated 16-block chunk 27. -/
open private Control_bald_layout_dyn.blocks0_27 from Control_bald_layout_dyn in
def noMetadataArm : Option Nat := do
  let .construct "bald_layout_dyn::DynamicMetadataState" (some tag) [.move "_124" .other] ←
    at? data_fn_shape 60 "_120" | none
  guard (moved data_fn_shape 60 "_124" "_37")
  let arg := localName "_748" "_743"
  let result := localName "_747" "_742"
  guard (moved data_fn_shape 432 arg "_120")
  guard (at? data_fn_shape 432 result ==
    some (.call "bald_layout_dyn::{bald_layout_dyn::DynamicMetadataState}::into_metadata"
      [.move arg .other]))
  let label ← ["bald_layout_dyn::DynamicMetadataState::Disabled",
    "bald_layout_dyn::DynamicMetadataState::Enabled"][tag]?
  let pc ← variant fn_intoInfo 0 "_1" label
  let .construct "core::option::Option<bald_layout_types::DynamicMetadata>" (some 0) [] ←
    at? data_fn_intoInfo pc "_0" | none
  variant Control_bald_layout_dyn.blocks0_27 1 result noneTag

def shapeInfo : Option (Option Unit) := do
  let arm ← noMetadataArm
  guard (bool_fn_shape.edge? arm == some (.jump 487))
  let info := localName "_800" "_794"
  let pair := localName "_746" "_741"
  let slot := localName "_744" "_739"
  let dest := localName "_1087" "_1074"
  guard (field data_fn_shape 487 pair 0 == some (.move info .other))
  guard (field data_fn_shape 487 pair 1 == some (.int .u64 0))
  guard (bool_fn_shape.edge? 487 == some (.jump 488))
  guard (bool_fn_shape.edge? 488 == some (.jump 489))
  guard (moved data_fn_shape 489 slot (pair ++ ".0"))
  guard (moved data_fn_shape 721 dest slot)
  guard (field data_fn_shape 722 (localName "_1078" "_1065") 6 == some (.move dest .other))
  let .construct "core::option::Option<bald_layout_types::DynInfo>" (some tag) fields ←
    at? data_fn_shape 487 info | none
  match tag, fields with
  | 0, [] => some none
  | 1, [_] => some (some ())
  | _, _ => none

/-- Project field 6 of DynShape through PreparedLayout.dyn_info,
Option::map(Box::new), DynamicState.info and Layout.dynamic. -/
def finishInfo (info : Option Unit) : Option (Option Unit) := do
  let tmp := localName "_1957" "_1939"
  guard (moved data_fn_prepare 133 "_187" "_6.6")
  guard (moved data_fn_prepare 1117 tmp "_187")
  guard (field data_fn_prepare 1130 (localName "_1921" "_1903") 6 == some (.move tmp .other))
  guard (moved data_fn_finish 0 "_10" "_2.prepared")
  guard (moved data_fn_finish 0 "_27" "_10.dyn_info")
  guard (moved data_fn_finish 208 "_349" "_27")
  guard (at? data_fn_finish 208 "_348" == some (.call "core::option::{core::option::Option<T>}::map"
    [.move "_349" .other, .constant "const alloc::boxed::{alloc::boxed::Box<T>}::new<bald_layout_types::DynInfo>"]))
  guard (field data_fn_finish 209 "_347" 0 == some (.move "_348" .other))
  guard (field data_fn_finish 237 "_285" 4 == some (.move "_347" .other))
  return info.map id

def layoutInfo (fast : Option Bool) := do
  let .true ← fast | none
  let info ← shapeInfo
  finishInfo info

theorem arm : noMetadataArm = some 486 := by decide +kernel
theorem shape : shapeInfo = some none := by decide +kernel
theorem finish (v : Option Unit) : finishInfo v = some v := by
  cases v with
  | none => decide +kernel
  | some x => cases x; decide +kernel

theorem projection : layoutInfo (some true) = some none := by
  simp [layoutInfo,shape,finish]

#print axioms arm
#print axioms shape
#print axioms finish
#print axioms projection
end LinkReference.Equivalence.DriverNoDynamicInfo
