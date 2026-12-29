import DriverGroupStateEval
import DriverGroupStateControl

/-! Generate as for DriverInputGroupsOperands with the additional
-control-data groups flag on bald_input.ullbc. Keep every normal write
to the borrowed group, the directory vector and the temporaries between
the calls and those two stores. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
open Aeneas.Control.Data Control_bald_input

def writes (table : Table) (pc : Nat) : List Write :=
  ((table.row? pc).getD []).filter fun w =>
    ["(*_135)", "_113", "_156", "_155", "_190", "_269", "_268", "_293"].contains w.place

def project (word : List Nat) := word.flatMap (writes data_fn_groups)

theorem projectAppend (xs ys : List Nat) :
    project (xs ++ ys) = project xs ++ project ys := List.flatMap_append

def ending : Tail → List Write
  | .search _ => block false
  | _ => []

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem projectStart (replace : Bool) :
    project (startRow replace) = if replace then block true else [] := by
  cases replace <;> decide +kernel

theorem projectEnd (t : Tail) : project (endRow t) = ending t := by
  cases t with
  | search b => cases b <;> decide +kernel
  | _ => decide +kernel

#print axioms projectStart
#print axioms projectEnd
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
