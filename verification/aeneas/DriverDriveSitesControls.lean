import DriverDriveSites

/-! Mutations of the extracted tables and outcome boundaries. -/
namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Controls

def reversed := fn_expandedRun.set! 2 (some ⟨[], .switch (.variant "_5")
  [("core::ops::control_flow::ControlFlow::Continue",15),
   ("core::ops::control_flow::ControlFlow::Break",3)] none⟩)

theorem rejectReversal : runBody reversed ≠ runBody fn_expandedRun := by
  rw [inner]; decide +kernel

/-- Leave the CFG and all call names untouched, but take the wrong local
for prepared. -/
def wrong := data_fn_expandedRun.withRow 3
  [⟨"_17", .use (.move "(_5 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
   ⟨"_4", .use (.move "_16" .other)⟩]

theorem rejectPayload : expandedRunRows fn_expandedRun wrong = false := by decide +kernel

theorem rejectMissing : runBody (fn_expandedRun.set! 5 none) =
    .emit .load (.branch .invalid (.emit .residual .ret)) := by decide +kernel

variable {ε G P : Type}
attribute [local irreducible] callFull callExpanded

/-- Inhabited leaves for arbitrary output, including empty images.
No assumed equation about either caller. -/
def witness (g : G) (p : P) (b : ByteArray) : Leaves ε G P :=
  ⟨.ok (),.ok g,fun _ => .ok (),Except.ok,fun _ => .ok p,fun _ => .ok b,fun _ => false,id⟩

theorem success (g : G) (p : P) (b : ByteArray) :
    linkFull (witness (ε := ε) g p b) = .ok b := by
  rw [runEq _ rfl (by intro u _; exact ⟨rfl,rfl⟩)]
  change linkExpanded _ g = _
  rw [expandedEq _ _ (by intro u e _ _; rfl)]
  rfl

theorem prepareError (l : Leaves ε G P) (g : G) (e : ε) :
    callExpanded {l with prepare := fun _ => .error e} g =
      some (.returned (.error e)) := by
  rw [expandedResult]; rfl

theorem annotated (l : Leaves ε G P) (g : G) (p : P) (e x : ε) :
    callExpanded {l with
      prepare := fun _ => .ok p
      write := fun _ => .error e
      quotes := fun _ => true
      context := fun _ => x} g = some (.returned (.error x)) := by
  rw [expandedResult]; rfl

theorem setupError (l : Leaves ε G P) (e : ε) :
    callFull {l with setup := .error e} = some (.returned (.error e)) := by
  rw [fullResult]

theorem cancel (l : Leaves ε G P) (g : G) (e : ε) :
    callFull {l with
      setup := .ok ()
      inputs := .ok g
      implicitArgs := fun _ => .ok ()
      member := fun _ => .error e} = some (.dropped e) := by
  rw [fullResult]

#print axioms rejectReversal
#print axioms rejectPayload
#print axioms rejectMissing
#print axioms success
#print axioms prepareError
#print axioms annotated
#print axioms setupError
#print axioms cancel
end Controls
end LinkReference.Equivalence.DriverDriveSites
