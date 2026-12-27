import DriverDriveSetup

namespace LinkReference.Equivalence.DriverDriveSetup.Controls
open Control_bald_elf_memory DriverProductionObserve
open DriverFreshExits (argv)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Change only the false edge of the estimate-count gate. -/
def wrongEstimate := fn_start.set! 71 (some ⟨
  (fn_start[71]?.join.map (·.ops)).getD [],
  .switch (.value "move _76") [("true",72),("false",72)] none⟩)

theorem rejectEstimate : small wrongEstimate data_fn_start paths false = false := by
  unfold small
  rw [compactOK]
  decide +kernel

/-- Same typed constructors, wrong local in the Ok payload. -/
def wrongHandle := data_fn_start.withRow 185
  [⟨"_113", .construct "core::option::Option<bald_output_prepopulate::LayoutPrepopulate>"
      (some 0) []⟩,
   ⟨"_0", .construct "core::result::Result<core::option::Option<bald_output_prepopulate::LayoutPrepopulate>, anyhow::Error>"
      (some 0) [.move "_114" .other]⟩]

theorem rejectHandle : small fn_start wrongHandle paths false = false ∧
    readReturn (ε := Unit) (H := Unit) wrongHandle = none := by
  constructor
  · unfold small
    rw [compactOK]
    decide +kernel
  · rfl

/-- Replace four preparation workers by the foreground width. -/
theorem rejectWidth :
    let wrong := data_fn_start.withRow 23 [⟨"_45", .use (.copy "_9" .usize)⟩]
    ∀ m, priorRows fn_start wrong false true true true false m = false := by
  intro wrong m
  cases m <;> decide +kernel

theorem rejectArchive : fileStep 0 "a.a" = none := by decide +kernel
theorem rejectMany : immediate 1024 = false := by decide +kernel

/-- One transaction and one leaf implementation. Success on fresh out
despite a failing old setup. With an existing 32 MiB output the exact
call reaches the error, with the same fallback. -/
def output : Output String Unit Nat Nat :=
  ⟨fun tx => tx + 1, fun staging path span workers tmpfs compares =>
    if staging == 8 && path == "out" && span == (advice,advice) &&
        workers == 4 && !tmpfs && compares then .error "staging" else .ok none⟩

def aux (fallback : Except String Unit) : DriverDriveSites.Aux String Unit :=
  ⟨fun _ _ => fallback, fun _ => .ok (), Except.ok, fun _ => false, id⟩

theorem success :
    (install output 7 false (some 1296) (aux (.error "fallback"))).setup
      (DriverUnifiedScope.snapshot .caller) argv = .ok () :=
  callerReady ..

theorem failure : prepopulate output 7 false (some 1296) (some advice) =
    some (.error "staging") := existing _ _ _ _ _ rfl

def priorDisk : CoreLink.Files :=
  let disk := DriverUnifiedScope.snapshot .caller
  { disk with read := fun p =>
    if p = "out" then some ⟨Array.replicate advice 0⟩ else disk.read p }

theorem changedOutput :
    (install output 7 false (some 1296) (aux (.error "fallback"))).setup
      priorDisk argv = .error "staging" := by
  have h : (priorDisk.read "out").map ByteArray.size = some advice := by
    change some (Array.replicate advice (0 : UInt8)).size = some advice
    rw [Array.size_replicate]
  simp only [install, ite_true, h, failure]
  rfl

#print axioms changedOutput
#print axioms rejectEstimate
#print axioms rejectHandle
#print axioms rejectWidth
#print axioms rejectArchive
#print axioms rejectMany
#print axioms success
#print axioms failure
end LinkReference.Equivalence.DriverDriveSetup.Controls
