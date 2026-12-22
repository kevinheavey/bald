import ControlChunks
import Aeneas.Control.Data

/-! Check a smaller graph against every reachable or unreachable
block of a compiled program. A step may be skipped only when it emits
nothing and every possible successor has the same label. A retained
branch keeps its discriminant, arm labels and default. -/
open Aeneas.Control Aeneas.Control.Data
namespace Observe.Contract

abbrev Answers := Test → String

def successor (answers : Answers) : Exit → Option Nat
  | .jump k => some k
  | .switch test arms other => (arms.lookup (answers test)).or other
  | _ => none

abbrev Machine (α : Type) := Nat → Option (List α × Exit)

variable {α : Type}

inductive Trace (m : Machine α) (ask : Answers) : Nat → List α → Prop
  | done {i events} (here : m i = some (events,.ret)) : Trace m ask i events
  | step {i j events exit more} (here : m i = some (events,exit))
      (go : successor ask exit = some j) (tail : Trace m ask j more) :
      Trace m ask i (events ++ more)

def execute (m : Machine α) (ask : Answers) : Nat → Nat → Option (List α)
  | 0,_ => none
  | fuel+1,i => do
    let (events,exit) ← m i
    if exit = .ret then return events
    let j ← successor ask exit
    return events ++ (← execute m ask fuel j)

variable {m : Machine α} {ask : Answers} {i j fuel : Nat} {xs ys : List α}

theorem Trace.unique (a : Trace m ask i xs) (b : Trace m ask i ys) : xs = ys := by
  induction a generalizing ys with
  | done here =>
    cases b with
    | done there => rw [here] at there; cases there; rfl
    | step there go => rw [here] at there; cases there; contradiction
  | step here go _ ih =>
    cases b with
    | done there => rw [there] at here; cases here; contradiction
    | step there move tail =>
      rw [here] at there
      cases there
      rw [go] at move
      cases move
      rw [ih tail]

theorem traced (run : execute m ask fuel i = some xs) : Trace m ask i xs := by
  induction fuel generalizing i xs with
  | zero => contradiction
  | succ fuel ih =>
    cases here : m i with
    | none => simp [execute,here] at run
    | some value =>
      obtain ⟨events,exit⟩ := value
      by_cases last : exit = .ret
      · subst exit
        simp [execute,here] at run
        subst xs
        exact .done here
      cases go : successor ask exit with
      | none => simp [execute,here,last,go] at run
      | some j =>
        cases rec : execute m ask fuel j with
        | none => simp [execute,here,last,go,rec] at run
        | some more =>
          simp [execute,here,last,go,rec] at run
          subst xs
          exact .step here go (ih rec)

def rename (tag : Nat → Nat) : Exit → Exit
  | .jump j => .jump (tag j)
  | .switch test arms other => .switch test (arms.map (fun (v,k) => (v,tag k))) (other.map tag)
  | exit => exit

private theorem lookup (tag : Nat → Nat) (arms : List (String × Nat)) (k : String) :
    (arms.map (fun (v,n) => (v,tag n))).lookup k = (arms.lookup k).map tag := by
  induction arms with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨v,n⟩ := a
    cases same : k == v <;> simp [List.lookup,ih,same]

theorem hit {arms : List (String × Nat)} {k : String}
    (h : arms.lookup k = some j) : (k,j) ∈ arms := by
  induction arms with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨v,n⟩ := a
    cases same : k == v with
    | false => exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,same] using h))
    | true =>
      simp [List.lookup,same] at h
      simp [h,eq_of_beq same]

theorem renamed (tag : Nat → Nat) {exit : Exit} (go : successor ask exit = some j) :
    successor ask (rename tag exit) = some (tag j) := by
  cases exit with
  | jump => cases go; rfl
  | switch t arms other =>
    simp only [successor,rename,lookup] at go ⊢
    cases h : arms.lookup (ask t) <;> simp [h] at go ⊢ <;> simp [go]
  | _ => contradiction

def onlyTo (k : Nat) : Exit → Bool
  | .jump j => j == k
  | .switch _ arms other => arms.all (·.2 == k) && other.all (· == k)
  | _ => false

theorem reached {exit : Exit} {k : Nat} (go : successor ask exit = some j)
    (check : onlyTo k exit) : j = k := by
  cases exit with
  | jump => cases go; simpa [onlyTo] using check
  | switch t arms other =>
    simp only [onlyTo,Bool.and_eq_true] at check
    simp only [successor] at go
    cases h : arms.lookup (ask t) with
    | none =>
      simp [h] at go
      simpa [go] using check.2
    | some x =>
      simp [h] at go
      subst x
      have := hit h
      simpa using (List.all_eq_true.mp check.1 _ this)
  | _ => contradiction

end Observe.Contract
