import DriverFrontJoined

/-! Test the exact handoff. Removing one from the reported count inhibits
the fast return even with the same successful reader state. A second
ReadAll at the ordinary default cannot substitute the other strip policy. -/
namespace DriverFrontJoined
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence.DriverProductionCommand (scanned)
open DriverParseFrontRead (line before)
open BaldStageCommand (First ReadAll parts)
open DriverParsedState (State FrontCalls Ops trace afterRead frontWith)

theorem sameRead {strip s n t} (h : Joined strip s n t) {u b}
    (fresh : First u before) (read : ReadAll (line strip) u before b) :
    u = s ∧ b = parts t ∧ ¬ CommandOptions.Carries (scanned (!strip) paths) b := by
  have eq := fresh.fresh.symm.trans h.first.fresh
  rw [ok.injEq] at eq
  subst u
  obtain ⟨rfl,_⟩ := DriverParsedState.sameRead read h.ran
  refine ⟨rfl,rfl,fun opposite => ?_⟩
  have bad := (stripAll h.scannedState).symm.trans (stripAll opposite)
  cases strip <;> cases bad

theorem shortCount {strip s n t} (h : Joined strip s n t)
    (calls : FrontCalls Unit) (ops : Ops) (loaded : UInt8) :
    ∃ log u, afterRead (frontWith calls) ops .gnu false loaded (raw strip) (n.val - 1) t =
      .slow log u := by
  have lt : n.val - 1 < (raw strip).length := by
    rw [← h.words.length_eq,← h.full,h.count]
    cases strip <;> decide
  simp [afterRead, DriverParsedState.settled calls h.quiet, lt.le, lt.ne]

private def calls : FrontCalls Unit where
  short _ _ _ _ := some (.error "unexpected section")
  exports _ _ := some (.error "unexpected export")

private def ops : Ops where
  hash h _ := h
  push a _ := a
  parse _ _ := ([],.error "unexpected metadata")

/-- Run the real default and start with the exact line and Before of
joined. Observe both sides of the read-count branch at its returned t. -/
private def observe (strip : Bool) (shorten : Bool) :
    Option (Nat × Bool × Bool × List DriverParsedState.Effect) :=
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default (σ := Unit)
    bald_args_plain.words.start s before (line strip)).match with
  | .ok (n,t) =>
    let k := if shorten then n.val - 1 else n.val
    match afterRead (frontWith calls) ops .gnu false 15 (raw strip) k t with
    | .continued log u => some (k,true,u.common.args.strip_all,log)
    | .slow log u => some (k,false,u.common.args.strip_all,log)
    | _ => none
  | _ => none

#guard observe false false == some (7,true,false,trace 15)
#guard observe true false == some (8,true,true,trace 15)
#guard observe false true == some (6,false,false,trace 15)
#guard observe true true == some (7,false,true,trace 15)

#print axioms sameRead
#print axioms shortCount
end DriverFrontJoined
