import DriverAliasLater
import DriverAliasStateExamples
import DriverSectionEditsStateControls
import DriverDiagnoseJoinControls
import DriverQuietLtoCases
import Batteries.Tactic.OpenPrivate

/-! Keep the caller/provider order and both file-global rows of the PC32
job. Contrast a real alias write, an excluded file and the ARM lookup
boundary with the successful path. -/
namespace LinkReference.Equivalence.DriverAliasLater.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagnosedBinder DriverDiagnoseJoin
open DriverDiagnoseJoin.Controls
open private before trial from DriverDiagnoseJoinControls
open DriverAliasStateControls
open bald_elf_section_edits.DriverSectionEditsState
open bald_elf_section_edits.DriverSectionEditsState.Controls
open private live blankFile from DriverSectionEditsStateControls
open DriverReservedStateCases
open DriverReservedState
open private object from DriverReservedStateBind
open DriverQuietLtoCases in
attribute [local instance] instForeignUnit_driverQuietLtoCases instCallsUnit_driverQuietLtoCases
local instance : bald_elf_section_edits.Foreign Unit := by constructor <;> exact Unit

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

open DriverDiagClosed.Controls in
open private obj file from DriverDiagClosedControls in
private def caller := obj (file true false false)

open DriverDiagClosed.Controls in
open private obj file from DriverDiagClosedControls in
private def provider := obj (file false true false)

private def view : Views Unit Unit Unit World where
  features _ := 2#u16
  aliasState _ := DriverAliasStateControls.resolution
  editState _ := live
  reservedState _ := state
  aliasFile _ := DriverAliasStateControls.obj
  editFile _ := blankFile
  reservedFile _ := object 183#u16

private def lto : DriverQuietLto.Views Unit Unit :=
  ⟨(),fun _ => DriverQuietLtoCases.resolution,fun _ => Slice.new _⟩

/-- Both file loans survive allocation, the script check and the
x86-64 return. The reserved template itself has the wrong machine. -/
theorem populated :
    before.args.files.val.length = 2 ∧
    before.res.file_globals.val.map (·.val) = [[0#u32],[0#u32]] ∧
    before.res.globals.val.length = 1 ∧
    Later (install view lto trial) before before.res before.res ∧
    post (install view lto trial) before before.res = some before.res := by
  have h : Later (install view lto trial) before before.res before.res := by
    refine later view lto trial before rfl rfl
      (bald_script_gc_roots.DriverAliasState.empty_ids _ rfl) rfl rfl
      (.inr ?_) caller rfl rfl
    intro f mem
    rw [across,Slice.from_val] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    change (2#u16).val % 2 = 0
    decide
  exact ⟨rfl,rfl,rfl,h,(routeResult view lto trial before h rfl rfl rfl).1⟩

/-- A returned changed resolution must not get the identity writeback. -/
theorem aliasWrite :
    let r := DriverAliasStateControls.resolution
    bald_script_gc_roots.DriverAliasState.discardedAliasValues r files (rows true) false =
      ok zeroed ∧ unchanged before.res r zeroed = none := by
  refine ⟨discarded,?_⟩
  have changed : zeroed ≠ DriverAliasStateControls.resolution := by
    intro eq
    exact sensitive (discarded.trans (congrArg ok eq))
  simp [unchanged,changed]

private def flagged := { view with features := fun _ => 3#u16 }

/-- Change only the decoded GNU exclusion bit. Dropping the outer option
would turn the unsupported path into an apparent success. -/
theorem excluded :
    references flagged before.args before.res false (some none) = none ∧
    references flagged before.args before.res false none = some before.res := by
  have hit : ¬ ClearGNU (across (sectionFile flagged) before.args.files) := by
    intro clear
    have bad := clear (sectionFile flagged caller) (List.Mem.head _)
    exact absurd (show (3#u16).val % 2 = 0 from bad) (by decide)
  have cold := (excluded_path _ (editLoan flagged before.res) hit).2
  constructor
  · change edited flagged before.res (checkReferences (some none) false false
      (across (sectionFile flagged) before.args.files) (editLoan flagged before.res)) = none
    rw [cold]
    rfl
  · exact same _ (editLoan flagged before.res)

theorem lookup (i : UndefinedDiagnosticInputs (σ := Unit)) (first : File Unit)
    (head : i.files.val.head? = some first) (arm : first.e_machine = 183#u16)
    (final_ : i.relocatable = false) :
    dynamic view i before.res = none := by
  have start : (across (machineFile view) i.files).val.head? = some (machineFile view first) := by
    simp only [across,Slice.from_val,List.head?_map,head,Option.map_some]
  have reached := DriverReservedState.reaches_lookup (view.reservedState before.res) _ _ start arm
  simp only [dynamic,DriverReservedState.afterMarkers,final_,reached]
  rfl

/-- Change the first machine only. Bind stops before the lookup,
whereas disabling the test in the file view would hide the change. -/
theorem arm :
    ∃ o : File Unit, o.e_machine = 183#u16 ∧
      dynamic view { before.args with files := Slice.from [o,provider] (by scalar_tac) } before.res = none := by
  let o := { caller with e_machine := 183#u16 }
  exact ⟨o,rfl,lookup _ o rfl rfl rfl⟩

/- With the same fail-on-use foreign calls, a nonempty name slice
does not supply the successful LTO result. -/
#guard DriverQuietLtoCases.QuietNames == [true,false]

#print axioms arm
#print axioms populated
#print axioms aliasWrite
#print axioms excluded
#print axioms lookup
end LinkReference.Equivalence.DriverAliasLater.Controls
