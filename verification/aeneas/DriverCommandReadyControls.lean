import DriverCommandReady
import CommandDriver
import DriverGnuDomainExamples

/-! Exercise both strip choices with a deliberately stale inactive cursor
in the command witness. Readiness survives, literal parts equality fails. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain DriverProductionCommand
open DriverCommandReadyFront (FrontCalls frontWith)
open DriverOptionsFinish (Roots)
open DriverAfterOptions (before)
open BaldStageCommand (parts)
open DriverPositiveExample.PC (files)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem different (strip : Bool) (front : FrontCalls Unit) (roots : Roots) :
    ∃ (d : CommandClaim.Driver Unit) (line : Slice Str), ∃ b n t,
      List.Forall₂ CommandWords.Text line.val (argv strip ["a.o","b.o"]) ∧
      CommandClaim.Took d files (argv strip ["a.o","b.o"]) b [] ∧
      bald_args_plain.words.start d.first (before Unit) line = ok (n,t) ∧
      frontWith front t = some ([],.ok t) ∧ b ≠ parts t ∧
      ∀ flag, CommandEnd.Ready (finalState t flag) b := by
  obtain ⟨base⟩ := CommandDriver.driver_possible
  let d : CommandClaim.Driver Unit :=
    {base with
      before := {before Unit with native_argv.consumed := 1#usize}
      start := ⟨base.start.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩}
  have h := DriverStripParity.toggle (strip := true) (paths := ["a.o","b.o"]) pc strip
  obtain ⟨_,line,texts,_⟩ := invocation h d.start.fresh
  obtain ⟨b,n,t,taken,_,ran,_,settled,after⟩ :=
    handoff front roots (fun _ _ _ x => x) d h texts
  refine ⟨d,line,b,n,t,texts,taken,ran,settled,?_,fun flag => (after flag).2.2.1⟩
  obtain ⟨_,_,expanded,words,_,u,other,_,rfl⟩ := taken.read
  have plain := congrArg (fun x : CoreLink.Snapshot (List String) => x.run files)
    (expandPlain .gnu 15 (responseFree h))
  cases expanded.symm.trans plain
  cases Slice.eq_iff _ _ |>.mpr (CommandClaim.line_unique words texts)
  obtain ⟨_,left⟩ := shape h d.start texts other
  obtain ⟨_,right⟩ := shape h (w := before Unit) ⟨d.start.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩ texts ran
  intro eq
  have cursor := congrArg (fun x : CommandOptions.Bald Unit => x.input.native_argv.consumed.val) eq
  rw [left,right] at cursor
  cases strip <;> change 1 = 0 at cursor <;> contradiction

#print axioms different
end LinkReference.Equivalence.DriverCommandReady
