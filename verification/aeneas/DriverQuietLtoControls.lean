import DriverQuietLto
import DriverQuietLtoCases
import DriverResolutionStateControls

/-! Scan all non-drop operations on the selected paths for unexpected
uses. Also exercise the fixed GNU policy with the actual borrowed check
and the same x86-64 fixtures used by DriverResolutionState. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverQuietLto
open Aeneas.Control DriverResolutionState
open Control_bald_elf_prepare Control_bald_elf_finish Control_bald_elf_finish_resolution
open Control_bald_elf_provide_facts Control_bald_elf_driver_state

-- Avoid matching the bound regions '_14 etc. in generic trait names.
private def uses (localId : String) (s : String) : Bool :=
  (((s.replace "'_0_1" "region").replace "'_" "'r").splitOn "_").drop 1 |>.any fun rest =>
    (rest.takeWhile Char.isDigit).toString == localId

private def touches (localId : String) : Op → Bool
  | .assign dst src | .call dst src => uses localId dst || uses localId src
  | .mention s | .tag s | .check s => uses localId s
  | .drop _ => false

private def atPCs (p : Program) (pc : List Nat) (localId : String) :=
  pc.filter fun i => (instructions p.toList i).any (touches localId)

#guard atPCs fn_prepare objectStepPCs "216" == []
#guard atPCs fn_prepare countStepPCs "1062" == []
#guard atPCs fn_prepare countStepPCs "1063" == []
#guard atPCs fn_prepare noReplacementPCs "1078" == [776,780,818,821] ||
  atPCs fn_prepare noReplacementPCs "1077" == [776,780,818,821]
#guard atPCs fn_early earlyReturnPCs "3" == [0,1]
#guard atPCs fn_defined withoutSectionsPCs "2" == []
#guard atPCs fn_record withoutProvidesPCs "3" == []
#guard atPCs fn_gateway noVeneersPCs "4" == [7,30]
#guard atPCs fn_resume (nativeFilesPCs ++ fileStepPCs.tail ++ exhaustedPCs.tail) "1" == [0,24,28,32]
#guard atPCs fn_cross indicesPCs "1" == [0,1]
#guard atPCs fn_finish (toOutputPCs ++ toMergePCs.tail ++ toRequestPCs.tail) "14" == [1,350]
#guard atPCs fn_run (pcs true true) "10" == [3,126,129,477]

open DriverDiagLive.Controls DriverResolutionState.Controls
open private resolution from DriverDiagLiveControls
open private finish unchanged args restoring changed hasWinner from DriverResolutionStateControls
attribute [local instance] instForeignUnit_driverDiagLiveControls instCallsUnit_driverDiagLiveControls
open DriverQuietLtoCases in
attribute [local instance] instForeignUnit_driverQuietLtoCases instCallsUnit_driverQuietLtoCases

private def view : Views Unit Unit :=
  ⟨(),fun _ => DriverQuietLtoCases.resolution,fun _ => Slice.new _⟩

private def refused (weak : Bool) : Option Bool := do
  let res ← fromBinder true false finish (install view unchanged) (args weak) (resolution weak)
  match (diagnose_live_undefined .alone () res (args weak)).match with
  | .ok (.Err _,_,_) => some true
  | .ok (.Ok _,_,_) => some false
  | _ => none

#guard refused true == some false
#guard refused false == some true
#guard (fromBinder true false finish (install view restoring) (args true) (resolution true)).map
  hasWinner == some true

#print axioms checked
end bald_undefined_diagnose.DriverQuietLto
