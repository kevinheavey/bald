import DriverCommandRoot
import DriverPostOptions

/-! Specialize the driver's startup to the exact Before used by
DriverPostOptions. First alone only constrains the active-token flag,
not the tokens or their consumed count. Keep the same initial state,
search implementation and script reader. -/
namespace LinkReference.Equivalence.DriverCommandRoot
open Aeneas Aeneas.Std Result bald_args
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverProductionCommand
open BaldStageCommand (parts settings)
open DriverOptionsFinish (PS Roots written)
open DriverParsedState (FrontCalls Ops resumed)
open DriverPostOptions (Delivered)

variable {σ ε : Type} [Foreign σ] (d : CommandClaim.Driver σ)
  {disk : Files} {strip : Bool} {paths : List String} {line : Slice Str}

def quiet : CommandClaim.Driver σ :=
  {d with before := DriverAfterOptions.before σ, start := ⟨d.start.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩}

variable (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
  (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)

/-- Identify the command witness with these very reader parts, then
carry the final state's settings and the asked policy into the root. -/
theorem reader (fit : CommandFiles.Fits disk) (h : Domain disk (argv strip paths))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths)) :
    ∃ n t, let final := written (resumed t)
      Delivered front ops loaded roots error strip paths line d.first n t final ∧
      CommandClaim.Took (quiet d) disk (argv strip paths) (parts t) [] ∧
      CommandAsked.read (quiet d) disk (argv strip paths) = some (CommandAsked.asked (parts final)) ∧
      Policy (CommandAsked.asked (parts final)) ∧
      CommandClaim.arguments (quiet d) disk (argv strip paths) =
        some (settings (parts final) (argv strip paths),leavesOf disk paths) ∧
      command (quiet d) disk (argv strip paths) =
        some (settings (parts final) (argv strip paths),paths) := by
  obtain ⟨n,t,sent⟩ := DriverPostOptions.domain front ops loaded roots error h d.start.fresh texts
  obtain ⟨b,took,_,seen,_,_⟩ := DriverProductionCommand.read (quiet d) h
  have same : b = parts t := by
    obtain ⟨raw,rust,expanded,words,run⟩ := took.read
    have plain := congrArg (fun x : Snapshot (List String) => x.run disk)
      (expandPlain .gnu 15 (responseFree h))
    cases expanded.symm.trans plain
    cases Slice.eq_iff _ _ |>.mpr (CommandClaim.line_unique words texts)
    exact CommandClaim.read_unique run ⟨n,t,sent.read,sent.full,rfl⟩
  subst b
  exact ⟨n,t,sent,took,seen,sent.policy,by rw [sent.projected,arguments _ fit h],
    by rw [sent.projected,command_eq _ fit h]⟩

#print axioms reader
end LinkReference.Equivalence.DriverCommandRoot
