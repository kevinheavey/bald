import DriverExportFit
import DriverPositiveExampleCommand
import DriverMissingStrongSelection
import SelectionStageMain

/-! Run the exports comparison on two existing selections. The fixed-address
PC32 link has an ordinary global f. Only the shared link owes it to the loader. -/
namespace DriverExportFit.Controls
open Std SystemLink SystemLink.Meaning SystemLink.Stages
open LinkReference.Equivalence.DriverPositiveExample
open LinkReference.Equivalence.DriverRouteEvidence.Witness (j1)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

private theorem selected :
    (LinkReference.System.program j1 : CoreLink.Snapshot _).run PC.files = .ok PC.program := by
  rw [← LinkEvaluate.go_is]
  exact PC.programs

private theorem fixed : PC.program.options.static = true :=
  DriverNoInterpreter.program_static (j := j1) (by kernel_rfl) selected

private def extras : Report where
  exports := .ofList (boundaries ["_end"] ["hooks"] ["API"])

theorem positive :
    (extras.chosen PC.program).1.misexported PC.program = [] := by
  exact constructed fixed ["_end"] ["hooks"] ["API"] rfl

theorem empty :
    (({} : Report).chosen PC.program).1.misexported PC.program = [] :=
  no_exports fixed rfl

/-- Add just the global f to the allowed rows. -/
theorem spurious :
    let bad := {extras with exports := extras.exports.insert ("f",none)}
    ("f",none) ∈ (bad.chosen PC.program).1.misexported PC.program := by
  dsimp only
  rw [static_discrepancy fixed]
  constructor
  · exact HashSet.mem_insert_self
  · cbv

open DriverMissingStrong

private theorem required :
    (exported Pair.program.options Pair.program.link).map (Chosen.exportOf Pair.program) =
      [("_start",none),("f",none)] := by cbv

private theorem possible :
    (exportable Pair.program.options Pair.program.link).map (Chosen.exportOf Pair.program) =
      [("_start",none),("f",none)] := by cbv

private def shared : Chosen where
  exports := .ofList [("_start",none),("f",none)]

theorem complete : shared.misexported Pair.program = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x
  rw [discrepancy,required,possible]
  simp only [shared,HashSet.mem_ofList,List.contains_iff_mem]
  rintro (⟨yes,no⟩ | ⟨yes,no,_⟩) <;> exact no yes

/-- Remove just f, preserving the other required definition. -/
theorem missing :
    ("f",none) ∈ {shared with exports := shared.exports.erase ("f",none)}.misexported
      Pair.program := by
  rw [discrepancy,required,possible]
  left
  simp

end DriverExportFit.Controls
