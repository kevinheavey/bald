import DriverQuietLtoCheck
import DriverQuietLtoPrepare
import DriverQuietLtoCarry
import DriverQuietLtoFinish
import DriverResolutionState

/-! Instantiate the shared call at run bb479. The control projection
uses normal, successful library edges and direct input discriminants.
The functional extraction begins at check itself. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverQuietLto
open DriverResolutionState Aeneas.Control
open Control_bald_elf_archive_prepare Control_bald_elf_prepare Control_bald_elf_finish
open Control_bald_elf_provide_facts Control_bald_elf_driver_state Control_bald_elf_driver
open Control_bald_elf_finish_resolution Control_bald_link_lto_plugin Control_bald_performance_policy
open bald_resolve_types (Resolution)
set_option maxRecDepth 32768

/-- Interpret the constructor identified by created, only on the path
where the original metadata iterator and replacement are both absent.
The projected value follows the PreparedLink moves in loaded, recorded,
appendFiles, returned and handoff. The whole-link mutable loans have
normal paths withoutSections, withoutProvides and indicesOnly. -/
def carry (α : Type) (ctor : List Op) (population prepare finish : List Nat) :
    Option (Slice α) := do
  let [.call dst "alloc::vec::{alloc::vec::Vec<T>}::new<bald_script_name::Name>()"] := ctor | none
  guard (dst == "_812" || dst == "_805")
  guard (population.contains 491 && population.contains 496 && population.contains 521)
  let v := alloc.vec.Vec.new α
  guard (prepare.contains 796 && !prepare.contains 805 && prepare.contains 817 &&
    prepare.contains 820 && prepare.contains 821 && prepare.contains 826 && prepare.contains 827)
  guard (finish.contains 1 && finish.contains 350 && finish.contains 351 &&
    finish.contains 431 && finish.contains 434)
  return alloc.vec.Vec.deref v

/-- Choose the matching numbering of finish temporaries. Both alternatives
have to reach exactly the same PCs. -/
def segment (a b : Option (List Nat)) (expected : List Nat) : Option (List Nat) :=
  if a == some expected then a else b

private theorem segment_ok {a b : Option (List Nat)} {l : List Nat}
    (h : a = some l ∨ b = some l) : segment a b l = some l := by
  unfold segment
  split
  · exact eq_of_beq ‹(a == some l) = true›
  · exact h.resolve_left (by simpa using ‹¬ (a == some l) = true›)

/-- In finish, the third move is the vector, borrowed at bb350.
In run the second assignment copies the request field. Only a shared
reborrow of that argument is passed to check. -/
def borrowed : Bool :=
  match (instructions fn_finish.toList 1).take 3,
      instructions fn_run.toList 3, instructions fn_run.toList 477 with
  | [_,_,.assign "_14" "move _8.lto_undefined"],
    _ :: .assign "_10" "copy _4.lto_undefined" :: _,
    _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      .assign "_634" "&(*_10) with_metadata(read _10.metadata)" :: _ => true
  | _,_,_ => false

theorem sharedBorrow : borrowed = true := by
  unfold borrowed
  rw [moved.2,guards.1,diagnosis.1]
  rfl

/-- Each scan is split into the repeatable native step and the exhausted
edge. Check the only whole-link loans before projecting the borrow. -/
def names (α : Type) : Option (Slice α) := do
  let _ ← walk fn_expandedRun.toList driverPick 5 6 0
  let _ ← walk fn_prepare.toList entryPick 107 77 0
  let _ ← walk fn_prepare.toList (fun _ => none) 112 6 107
  let _ ← walk fn_prepare.toList objectStepPick 1047 5 112
  let selectPath ← walk fn_prepare.toList noPluginPick 549 67 112
  guard (selectPath.contains 540)
  let _ ← walk fn_objects.toList (fun _ => none) 4 5 0
  let before ← walk fn_prepare.toList defaultObjectsPick 721 78 549
  guard (!before.contains 599)
  let _ ← walk fn_prepare.toList countStepPick 943 4 721
  let _ ← walk fn_direct.toList belowThresholdPick 3 3 0
  let _ ← walk fn_prepare.toList materializePick 772 21 721
  let _ ← walk fn_loaded.toList (fun _ => none) 6 7 0
  let pop ← walk fn_population.toList constructedPick 833 70 481
  let prep ← walk fn_prepare.toList noReplacementPick 1119 57 772
  let _ ← walk fn_early.toList earlyReturnPick 27 9 0
  let _ ← walk fn_defined.toList withoutSectionsPick 264 5 0
  let _ ← walk fn_record.toList withoutProvidesPick 382 7 0
  let _ ← walk fn_gateway.toList noVeneersPick 37 15 0
  let _ ← walk fn_resumeCall.toList (fun _ => none) 2 3 0
  let _ ← walk fn_resume.toList nativeFilesPick 26 9 0
  let _ ← walk fn_resume.toList fileStepPick 51 4 26
  let _ ← walk fn_resume.toList exhaustedPick 49 7 26
  let _ ← walk fn_cross.toList (fun _ => none) 2 3 0
  let x ← walk fn_finish.toList toOutputPick 138 73 0
  let y ← segment (walk fn_finish.toList toMergePick 257 84 138)
    (walk fn_finish.toList toMergeAltPick 257 84 138) toMergePCs
  let z ← segment (walk fn_finish.toList toRequestPick 434 128 257)
    (walk fn_finish.toList toRequestAltPick 434 128 257) toRequestPCs
  guard borrowed
  carry α (instructions fn_population.toList 491) pop prep (x ++ y ++ z)

theorem fromPreparation (α : Type) :
    names α = some (alloc.vec.Vec.deref (alloc.vec.Vec.new α)) := by
  unfold names
  rw [driver,entry,initialFlags,objectStep,noPlugin,objectsDefault,defaultObjects,
    countStep,belowThreshold,materialize,forwarded,constructed,noReplacement,earlyReturn,
    withoutSections,withoutProvides,noVeneers,closure,nativeFiles,fileStep,exhausted,
    indices,toOutput,segment_ok toMerge,segment_ok toRequest,sharedBorrow]
  rcases created with h | h <;> rw [h.1] <;> rfl

-- A changed control edge to the metadata write cannot certify this source.
#guard (carry Unit [.call "_812" "alloc::vec::{alloc::vec::Vec<T>}::new<bald_script_name::Name>()"]
  constructedPCs (805 :: noReplacementPCs) (toOutputPCs ++ toMergePCs ++ toRequestPCs)).isNone

variable {σ τ : Type} [Foreign σ] [bald_elf_lto_diagnostics.Foreign τ]

/-- Independent extractions give distinct nominal types. Quantify over
every read-only representation of the two borrowed arguments. The
empty branch observes neither representation and has no writeback. -/
structure Views (σ τ : Type) [Foreign σ] [bald_elf_lto_diagnostics.Foreign τ] where
  diagnostics : bald_elf_lto_diagnostics.bald_args_diagnostics.Diagnostics (σ := τ)
  resolution : Resolution (σ := σ) → bald_elf_lto_diagnostics.bald_resolve_types.Resolution (σ := τ)
  files : Slice (bald_input_types.ObjectFile (σ := σ)) →
    Slice (bald_elf_lto_diagnostics.bald_input_types.ObjectFile (σ := τ))

def policy (i : UndefinedDiagnosticInputs (σ := σ)) : bald_elf_lto_diagnostics.Policy :=
  ⟨i.ld_lld, (match i.unresolved with
    | .Default => .Default
    | .IgnoreAll => .IgnoreAll
    | .ReportAll => .ReportAll
    | .IgnoreInObjectFiles => .IgnoreInObjectFiles
    | .IgnoreInSharedLibs => .IgnoreInSharedLibs),
    (match i.undef_action with
    | .Fail => .Fail
    | .Warn => .Warn
    | .ReportOnly => .ReportOnly),
    i.shared,i.no_undefined,i.ignore_unresolved⟩

variable [bald_elf_lto_diagnostics.Calls τ]

def install (v : Views σ τ) (calls : ProjectedCalls σ) : ProjectedCalls σ :=
  { calls with check := fun i mask r =>
      (names (bald_elf_lto_diagnostics.bald_script_name.Name (σ := τ))).bind fun ns =>
      match (bald_elf_lto_diagnostics.check v.diagnostics (v.resolution r)
        (v.files i.files) ns mask (policy i)).match with
      | .ok (.Ok ()) => some ()
      | _ => none }

theorem checked (v : Views σ τ) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ)) (restored : Resolution (σ := σ)) :
    (install v calls).check inputs none restored = some () := by
  simp only [install,fromPreparation,Option.bind_some]
  rw [bald_elf_lto_diagnostics.DriverQuietLto.emptyNames _ _ _ _ _ _ rfl]
  rfl

/-- DriverResolutionState.afterFinish with its LTO premise discharged. -/
theorem afterFinish (v : Views σ τ)
    (allocate print : Bool) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ))
    (bound aliased restored : Resolution (σ := σ))
    (noCommon : bound.has_common = false)
    (aliasCall : calls.discarded_alias_values inputs bound = some aliased)
    (aliases : Writes AliasWrite bound aliased)
    (common : allocate = true → calls.discard_common inputs aliased = some aliased)
    (referenceCall : calls.check_script_discarded_references inputs false (some none) aliased = some restored)
    (references : Writes RestoreWrite aliased restored)
    (dynamic : calls.bind inputs restored = some restored)
    (gnu : inputs.ld_lld = false) (exe : inputs.shared = false)
    (script : inputs.script = none) (gc : inputs.gc_sections = false) :
    (route allocate print).bind (fun sites => atDiagnosis (install v calls) inputs sites bound) = some restored ∧
    Writes OrdinaryWrite bound restored ∧ restored.has_common = false := by
  exact DriverResolutionState.afterFinish allocate print (install v calls) inputs bound aliased
    restored noCommon aliasCall aliases common referenceCall references dynamic
    (checked v calls inputs restored) gnu exe script gc

#print axioms sharedBorrow
#print axioms fromPreparation
#print axioms checked
#print axioms afterFinish
end bald_undefined_diagnose.DriverQuietLto
