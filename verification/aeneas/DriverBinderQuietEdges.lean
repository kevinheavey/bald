import DriverBinderQuietControl

/-! Rejected edges are exits from the short-return proof. These paths
to stores use explicit additional decisions (e.g. successful lookup).
They do not assert that every script or COMMON causes a store. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderQuiet
open Aeneas.Control DriverResolutionState
open Control_bald_elf_common_policy Control_bald_resolve_dso_types Control_bald_elf_finish_resolution
open bald_resolve_types (Resolution)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {σ : Type} [Foreign σ]

theorem overridesEnd (s : Script σ) (r : Resolution (σ := σ)) :
    bounds (some s) ⟨fun _ _ => ok false⟩ false r = none := by rfl

theorem hasCommon (r : Resolution (σ := σ)) (h : r.has_common = true) :
    provides false r = none := by rw [gnu,h]; rfl

private def lookupHit : Test → Option Choice
  | .value "move _4" | .value "move _5" => some (.arm "false")
  | .variant "_20" | .variant "_24" => some (.arm "core::option::Option::Some")
  | _ => none

theorem boundsStore :
    walk fn_bounds.toList lookupHit 18 13 0 =
      some [0,1,2,5,6,7,8,9,14,15,16,17,18] ∧
    (ops fn_bounds.toList 16).take 3 =
      [.assign "_27" "copy (_24 as variant core::option::Option::Some)._0",
       .assign "_28" "bald_resolve_types::Definition::LinkerDefined {  }",
       .assign "_30" "&mut (*_2).globals"] ∧
    ops fn_bounds.toList 18 = [.assign "(*_29).2" "move _28"] := by
  exact ⟨rfl,rfl,rfl⟩

private def displaced : Test → Option Choice
  | .value "move _4" => some (.arm "false")
  | .value "move _5" | .value "move _15" | .value "move _20" | .value "move _29" =>
    some (.arm "true")
  | .variant "_10" | .variant "_17" => some (.arm "core::option::Option::Some")
  | .variant "(*_21).2" => some (.arm "bald_resolve_types::Definition::Dynamic")
  | _ => none

theorem providesStore :
    walk fn_provides.toList displaced 25 26 0 =
      some [0,1,2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25] ∧
    (ops fn_provides.toList 21).head? = some (.assign "_35" "&mut (*_1).globals") ∧
    (ops fn_provides.toList 23).take 2 =
      [.assign "_33" "&mut (*_34)",.assign "_40" "&two-phase-mut (*_1).original_script_defs"] ∧
    ops fn_provides.toList 25 =
      [.assign "_43" "bald_resolve_types::Definition::LinkerDefined {  }",
       .assign "(*_33).2" "move _43",
       .assign "(*_33).3" "read bald_resolve_types::RANK_STRONG"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Complete the list of operations between the loans pinned by postBind.
The filter takes archive visibility and two flags, and is_empty takes
the DSO slice. The other blocks between the calls perform no operations. -/
theorem between :
    (fn_bind[64]?.join.map Block.exit) = some
      (.switch (.value "move _142") [("true",65),("false",66)] none) ∧
    (fn_bind[65]?.join.map Block.exit) = some (.jump 78) ∧
    ([57,62,64,65,87,88,106] : List Nat).flatMap (ops fn_bind.toList) = [] ∧
    finishRoute = some [.bounds,.provides,.install] := by
  refine ⟨rfl,rfl,?_,finishSites⟩
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  rfl

#print axioms overridesEnd
#print axioms hasCommon
#print axioms boundsStore
#print axioms providesStore
#print axioms between
end bald_undefined_diagnose.DriverBinderQuiet
