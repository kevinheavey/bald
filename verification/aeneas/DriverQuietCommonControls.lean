import DriverQuietCommonFrame
import DriverDiagLiveControls
import Batteries.Tactic.OpenPrivate

/-! Exercise the two output loans with nonempty file globals and masks.
A changed bit forces the storage call. The result of that external
call independently determines whether to enter the rebuild block. -/
noncomputable section
namespace LinkReference.Equivalence.DriverQuietCommon.Controls
open Aeneas Aeneas.Std Aeneas.Control Control_bald_elf_finish
open DriverPostEdit DriverPostDispatch
open DriverPostApply (pair)
open bald_undefined_diagnose.DriverDiagLive.Controls
open private inputs resolution from DriverDiagLiveControls
attribute [local instance] instForeignUnit_driverDiagLiveControls
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private def masks := (inputs false true).discarded
private def current := resolution true
private def stale := {current with has_common := true}

theorem witness :
    current.file_globals.val.length = 1 ∧ masks.val.length = 1 ∧
    Reaches Nat current masks false ∧
    toEdit Nat pair stale masks = some (entry,[],stale,masks) ∧
    serial Nat current masks false ≠ some (entry,negatives,[],stale,masks) := by
  have p := forward Nat current masks false rfl
  refine ⟨rfl,rfl,p,(direct Nat stale masks).2.2.2.2.2,?_⟩
  rw [p.2.2]
  intro e
  have h := congrArg (fun v => v.2.2.2.1.has_common) (Option.some.inj e)
  exact Bool.false_ne_true h

private def changed (answer : Bool) (s : String) :=
  if s = "storage" then answer else input stale false s

private def stopAt (answer : Bool) : View Nat :=
  {view (changed answer) (guards (changed answer)) with
    stop := fun pc => pc == 550 || pc == 659}

theorem tested :
    guards (changed false) = negatives ∧
    guards (changed true) = [some false,some true,some false,some true] ∧
    traces fn_postEdit (stopAt false) 20 =
      some [[520,529,530,531,533,534,535,536,537,538,539,541,546,547,548,549,659]] ∧
    traces fn_postEdit (stopAt true) 20 =
      some [[520,529,530,531,533,534,535,536,537,538,539,541,546,547,550]] := by
  refine ⟨rfl,rfl,?_,?_⟩
  all_goals
    rw [← Array.toArray_toList (xs := fn_postEdit)]
    simp only [fn_postEdit,Array.toList_append,List.append_assoc]
    rfl

#print axioms witness
#print axioms tested
end LinkReference.Equivalence.DriverQuietCommon.Controls
