import CliGuardNames

/-! A switch can fail or request a retry before validation. A driver
exception can only consume a switch after validation succeeds. -/
open Aeneas Aeneas.Std Result CliText CliChoice.Extracted
namespace CliGuard
open CliGuard.bald_driver_options switch
attribute [local implicit_reducible] Str
set_option maxHeartbeats 2000000

def probe (d : Driver) (lld : Bool) : Bool :=
  match d with
  | .Macho | .Coff => false
  | _ => !lld

def afterCheck (d : Driver) (w : Str) (lld : Bool) : Option Matched → Action
  | none => .Unknown
  | some m =>
    let accept := Action.Accepted m (ignored w) (probe d lld)
    match d with
    | .Macho => if w = toStr "-y" then .ObsoleteY else
                if w = toStr "-i" then .UndocumentedI else accept
    | .Mingw => if w = toStr "-O" then .IgnoreO else accept
    | .Coff => if summary w then .Summary else accept
    | _ => accept

def priority (w : Str) (gold : Bool) : Option Action :=
  if w ∈ [toStr "--flavor", toStr "-flavor"] then some .LateFlavor else
  if w = toStr "--personality" ∨ (bytes (toStr "--personality=")).isPrefixOf (bytes w) then
    some .RemovedPersonality
  else if gold ∧ w ∈ [toStr "--icf", toStr "--spare-program-headers"] then some .JoinNext
  else none

variable {σ : Type} [CliWidths.Tables σ]

theorem validated_eq (d : Driver) (w : Str) (lld : Bool) {v : Option Matched}
    (h : validate d w = ok v) :
    validated d w lld = ok (afterCheck d w lld v) := by
  rw [validated, h, bind_ok]
  cases v with
  | none => rfl
  | some m =>
    cases d
    case Coff =>
      dsimp only
      rw [← Aeneas.Std.bind_assoc]
      erw [report, bind_ok]
      cases lld <;> simp [afterCheck, probe, relink] <;> split <;> rfl
    all_goals
      cases lld <;> simp [afterCheck, probe, core.str.traits.PartialEqStr.eq, relink] <;>
        split_ifs <;> rfl

theorem early (d : Driver) (w : Str) (gold lld : Bool) :
    inspect d w gold lld =
      match priority w gold with
      | some a => ok a
      | none => validated d w lld := by
  simp only [inspect, core.str.traits.PartialEqStr.eq, bind_ok, starts, decide_eq_true_eq,
    ← distribute, priority, List.mem_cons, List.not_mem_nil, or_false]
  cases gold <;> simp <;> split_ifs <;> simp_all

end CliGuard
