import DriverPostDefaultsFinish
import DriverPostDefaultsMir

/-! Post-resolution defaults from the actual option reader. No equality
to the reference Job or assumption about a successful apply is needed. -/
namespace DriverPostDefaults
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence
open DriverParsedState (State FrontCalls Ops resumed)
open DriverOptionsFinish (written Roots)
open DriverPostOptions (Delivered)
open DriverFrontJoined (Joined paths)
open DriverParseFrontRead (line)
open bald_args_finish (finish build Rest)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Caller interface for any GNU direct reader invocation. The intervening
caller must pass the delivered state to finish. This works for arbitrary
Rest implementations and does not presume the result's option values. -/
theorem ofFinish {σ ε R : Type} [Foreign σ] {disk strip ps}
    {s t u : State σ} {n} {words : Slice Str} {front : FrontCalls σ} {ops : Ops} {loaded : UInt8}
    {roots : Roots} {error : State σ → Bool → Bool → Str → ε}
    (domain : DriverGnuDomain.Domain disk (DriverGnuDomain.argv strip ps))
    (first : BaldStageCommand.First s (DriverAfterOptions.before σ))
    (texts : List.Forall₂ CommandWords.Text words.val (DriverGnuDomain.argv strip ps))
    (d : Delivered front ops loaded roots error strip ps words s n t u)
    {I : Rest (σ := σ) R} {r r' out}
    (ran : finish I u gnu r = ok (.Ok out,r')) : Applied ⟨out.common,out.elf⟩ := by
  have h := fromRead domain first texts d.read
  rw [← d.state] at h
  exact applyOff (finished h d.ready ran)

section
local instance : bald_args.Foreign Unit := CommandDriver.world

/-- No read, finish_options, build, dispatch or application success premise.
The builder is run on the delivered state, independently of settle.
The final conjunct handles any actual successful full finish from it. -/
theorem pc (strip : Bool) :
    ∃ s n t, Joined strip s n t ∧
    let u := written (resumed t)
    Plain u ∧
    (∀ {ε : Type} (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8)
      (roots : Roots) (error : State Unit → Bool → Bool → Str → ε),
      Delivered front ops loaded roots error strip paths (line strip) s n t u) ∧
    (∀ macho, bald_args_output_mode.OutputMode.resolve u.common.mode macho = ok (.Ok .Executable) ∧
      bald_args_output_mode.OutputMode.saw_shared u.common.mode = ok false) ∧
    (∀ id derived, ∃ out,
      build CommandCases.quiet u gnu () (.Executable,false) id derived = ok (.Ok out,()) ∧
      Applied ⟨out.common,out.elf⟩) ∧
    (∀ {R : Type} (I : Rest (σ := Unit) R) r r' out,
      finish I u gnu r = ok (.Ok out,r') → Applied ⟨out.common,out.elf⟩) := by
  obtain ⟨s,n,t,j⟩ := DriverFrontJoined.joined strip
  have p := fromRead j.domain j.first j.words j.ran
  have ready : CommandEnd.Ready (written (resumed t)) (BaldStageCommand.parts t) :=
    DriverOptionsFinish.transfer (DriverOptionsFinish.ready j.domain j.first j.words j.ran) rfl rfl
  refine ⟨s,n,t,j,p,?_,?_,?_,?_⟩
  · intro ε front ops loaded roots error
    exact DriverPostOptions.fromStart front ops loaded roots error j.domain j.first.fresh j.words j.ran
  · intro macho
    rw [p.mode]
    simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind,
      bald_args_output_mode.OutputMode.saw_shared,bald_args_output_mode.Gnu.was_shared]
  · intro id derived
    obtain ⟨out,run⟩ := existsBuild p ready.simple.fragment j.scannedState.elf.2.2 id derived
    exact ⟨out,run,applyOff (built p ready.simple.fragment run)⟩
  · intro R I r r' out run
    exact applyOff (finished p ready run)

end
#print axioms ofFinish
#print axioms pc
end DriverPostDefaults
