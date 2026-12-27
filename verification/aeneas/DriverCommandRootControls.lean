import DriverCommandRootGNU
import DriverCommandRootReader
import DriverProductionCommandControls

namespace LinkReference.Equivalence.DriverCommandRoot
open Aeneas Aeneas.Std Result bald_args
open DriverProductionCommand DriverProductionRoot DriverGnuDomain
open DriverPositiveExample.PC (first)
open DriverParsedState (FrontCalls Ops resumed)
open DriverOptionsFinish (Roots written)
open BaldStageCommand (parts settings)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def snapshot : CoreLink.Files where
  read p := if p = "a.o" then some first else none

/-- A concrete driver exists with the required startup and searches.
Both strip choices read two occurrences of the real caller. No ELF
reader or successful symbol resolution is needed for this prefix. -/
theorem twice :
    ∃ d : CommandClaim.Driver Unit, ∀ strip : Bool,
      let ps := ["a.o","a.o"]
      let args := argv strip ps
      command (quiet d) snapshot args = some (projected strip ps,ps) ∧
      CommandClaim.arguments (quiet d) snapshot args =
        some (projected strip ps,[.leaf ⟨"a.o",false,first⟩,.leaf ⟨"a.o",false,first⟩]) ∧
      ∀ (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8) (roots : Roots),
        ∃ (line : Slice Str), List.Forall₂ CommandWords.Text line.val args ∧
          ∃ n t, let final := written (resumed t)
            DriverPostOptions.Delivered front ops loaded roots (fun _ _ _ x => x)
              strip ps line d.first n t final ∧
            CommandAsked.read (quiet d) snapshot args = some (CommandAsked.asked (parts final)) ∧
            command (quiet d) snapshot args = some (settings (parts final) args,ps) := by
  obtain ⟨d⟩ := CommandDriver.driver_possible
  refine ⟨d,fun strip => ?_⟩
  intro ps args
  have h : Domain snapshot (argv strip ps) := by
    refine ⟨strip,ps,rfl,by decide,by decide,?_⟩
    intro p hp
    have eq : p = "a.o" := by simpa [ps] using hp
    subst p
    exact ⟨by decide +kernel,by decide +kernel,rfl,first,by simp [snapshot],caller⟩
  refine ⟨command_eq _ callerFits h,arguments _ callerFits h,?_⟩
  intro front ops loaded roots
  obtain ⟨_,line,texts,_⟩ := invocation h d.start.fresh
  obtain ⟨n,t,sent,_,seen,_,_,cmd⟩ :=
    reader d front ops loaded roots (fun _ _ _ x => x) callerFits h texts
  exact ⟨line,texts,n,t,sent,seen,cmd⟩

/-- If a worker rejects just the second occurrence, the first one
cannot stand in for it. The failure precedes all binding operations. -/
theorem secondFails {σ ρ : Type} [Foreign σ] [bald_output_apply_types.Foreign ρ]
    (d : CommandClaim.Driver σ) {i : BaldStage.Inner}
    (tail : LinkRoutes.Calls (Bald.Types i ρ))
    (parse : Bald.Settings → Nat → String → ByteArray → Option (Bald.Object ρ))
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    {disk : CoreLink.Files} {p : String} {strip : Bool}
    (fit : CommandFiles.Fits disk) (h : Domain disk (argv strip [p,p])) :
    let changed := fun x n path bytes => if n = 1 then none else parse x n path bytes
    (Bald.production (source d changed origin) tail).openInputs disk (argv strip [p,p]) = none := by
  intro changed
  exact (failed tail (frontCommand d changed origin i fit h) (i := 1) (by simp)
    (fun _ _ => rfl)).1

private def disk : CoreLink.Files where
  read p := if p = "z" then some ByteArray.empty else if p = "a" then some "a".toUTF8 else none

private def z : Sequence.Tree BaldStage.Given := .leaf ⟨"z",false,ByteArray.empty⟩
private def a : Sequence.Tree BaldStage.Given := .leaf ⟨"a",false,"a".toUTF8⟩

#guard directPaths disk [z,a,z] == some ["z","a","z"]
#guard (directPaths disk [z,.group [a],z]).isNone
#guard (directPaths disk [.group []]).isNone
#guard (directPaths disk [.leaf ⟨"z",true,ByteArray.empty⟩]).isNone
#guard (directPaths disk [.leaf ⟨"a",false,ByteArray.empty⟩]).isNone
#guard (directPaths disk [.leaf ⟨"missing",false,ByteArray.empty⟩]).isNone

#print axioms twice
#print axioms secondFails
end LinkReference.Equivalence.DriverCommandRoot
