import DriverInputGroupsGuards
import Control_bald_input_expansion_units

/-! Control cuts at the open_groups worker, the object dispatch after
mapping and detection, and the caller of Renumber.place. Choices use a
borrowed File under GNU, no binary or lazy flag, an Ok(Some object)
parser result and a One group. Abort/unwind is outside normal control. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas.Control Control_bald_input Control_bald_input_expansion_group
open Control_bald_input_expansion_units
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def resolution := region 0 [(0,.arm "bald_args_common::InputKind::File"),
  (1,.arm "alloc::borrow::Cow::Borrowed"),(121,flag false),(123,.other)]

theorem directCall :
    traces fn_resolve resolution 12 = some [[0,1,2,120,121,123,125,126,157]] ∧
    traces fn_one (region 0 [(1,.other),(9,next),(11,flag false)]) 14 =
      some [[0,1,7,8,9,10,11,17,18,25]] ∧
    traces fn_path (region 85 [(86,.arm "bald_input_expansion_units::kind::Kind::Object"),
      (87,flag false)] [90]) 8 = some [[85,86,87,89,90]] := by
  decide +kernel

theorem stamped :
    traces fn_object (region 0 [(1,flag true),(9,next)] [14]) 17 =
      some [[0,1,2,3,5,6,7,8,9,10,11,12,13,14]] ∧
    traces fn_eager (region 0 []) 4 = some [[0,1]] ∧
    traces fn_stamp (region 0 [(2,next),(3,present)] [25]) 11 =
      some [[0,1,2,3,22,23,24,25]] := by
  decide +kernel

def step (success : Bool) := region 85 [(86,present),(226,flag true),
  (231,if success then next else .arm "core::ops::control_flow::ControlFlow::Break"),
  (237,flag false),(239,flag false),(241,.other),(249,flag false)] [261,287]

/-- Only after the aggregate error check and possible debug work. The
direct success reaches place, a remaining error instead exits via ?. -/
theorem placement :
    traces fn_mode (step true) 30 = some [[85,86,225,226,227,230,231,232,233,
      234,235,236,237,239,241,248,249,259,260,261]] ∧
    traces fn_mode (step false) 12 = some [[85,86,225,226,227,230,231,287]] := by
  decide +kernel

def placing (zero : Bool) := region 0 [(4,next),(6,one),(13,flag true),
  (20,present),(22,if zero then .arm "0u32" else .other),(29,next)] [25,31]

theorem pushed :
    traces fn_last noTarget 6 = some [[0,1,3]] ∧
    traces fn_place (placing true) 25 =
      some [[0,1,2,3,4,5,6,7,13,14,15,16,20,22,23,24,27,28,29,30,31]] ∧
    traces fn_push (region 0 [(0,one)] [1]) 5 = some [[0,1]] ∧
    traces fn_place (placing false) 20 =
      some [[0,1,2,3,4,5,6,7,13,14,15,16,20,22,25]] := by
  decide +kernel

#print axioms directCall
#print axioms stamped
#print axioms placement
#print axioms pushed
end LinkReference.Equivalence.DriverProductionRoot.Groups
