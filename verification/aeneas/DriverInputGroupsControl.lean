import Control_bald_input
import Control_bald_input_expansion_group

/-! Normal ULLBC control, generated in both profiles. PC choices below
stand for the indicated values at Rust tests, never for destinations.
Observe every block including the two replacement sites (204 and 298).
The loops' mutable values and external calls are not translated by the
control backend. See DriverInputGroupsOperands for the operand checks. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas.Control Control_bald_input Control_bald_input_expansion_group

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def region (entry : Nat) (tests : List (Nat × Choice)) (stop : List Nat := [])
    (iteration := false) : View Nat where
  entry := entry
  iteration := iteration
  stop := fun pc => stop.contains pc
  emit := fun pc _ => [pc]
  onEdge := fun pc c =>
    match tests.lookup pc with
    | none => some []
    | some pick => if pick = c then some [] else none

def flag (b : Bool) : Choice := .arm (if b then "true" else "false")
def good (b : Bool) : Choice := if b then .arm "core::result::Result::Ok" else .other
def present := Choice.arm "core::option::Option::Some"
def next := Choice.arm "core::ops::control_flow::ControlFlow::Continue"

/-- after=None, no pending mode event, target=None, no script memory.
For Err, the File cannot be a producer and the earlier directory prefix
is empty. Success is One, which fails the Script test. -/
def row (success : Bool) (targetChanged := false) (emptyDirs := true) : View Nat :=
  region 53 [(54,present),(190,flag true),(194,flag false),
    (198,if targetChanged then present else .other),(216,good success),
    (223,.other),(256,flag success),(257,good success),(258,.other),
    (261,flag false),(263,.other),(268,flag false),(274,flag true),
    (275,flag emptyDirs),(279,flag false),(281,good success)] [204,298] true

def kept (success : Bool) : List Nat :=
  [53,54,189,190,191,192,193,194,197,198,215,216] ++
  if success then [217,218,219,222,223,254,255,256,257,258,260,261,270,285]
  else [220,222,223,254,255,256,262,263,267,268,271,272,273,274,275,276,281,284,285]

theorem scan (success : Bool) (word : List Nat) :
    Returns fn_groups (row success) word ↔ word = kept success := by
  have t : traces fn_groups (row success) 40 = some [kept success] := by
    cases success <;> decide +kernel
  rw [traces_exact t,List.mem_singleton]

#print axioms scan
end LinkReference.Equivalence.DriverProductionRoot.Groups
