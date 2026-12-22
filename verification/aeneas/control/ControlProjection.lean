import ControlContract

/-! The local check implies preservation of the entire trace for
every choice of external conditions, including error returns. -/
open Aeneas.Control Aeneas.Control.Data
namespace Observe.Contract

abbrev Events (α : Type) := Nat → List Write → List α

variable {α : Type}

def fromProgram (p : Program) (t : Table) (emit : Events α) : Machine α := fun i => do
  let some block ← p[i]? | none
  let row ← t.row? i
  return (emit i row,block.exit)

def valid [DecidableEq α] (m : Machine α) (k : Nat) (events : List α) (exit : Exit) : Bool :=
  (events == [] && onlyTo k exit) ||
    match m k with
    | none => false
    | some (expected,e) =>
      events == expected && (e == exit || (match e with
        | .jump next => onlyTo next exit
        | _ => false))

variable [DecidableEq α] {p : Program} {t : Table} {emit : Events α} {m : Machine α}
    {ask : Answers} {tag : Nat → Nat} {i j k : Nat} {xs ys : List α} {exit : Exit}

private theorem done (check : valid m k xs .ret) : Trace m ask k xs := by
  cases here : m k with
  | none => simp [valid,onlyTo,here] at check
  | some step =>
    obtain ⟨events,e⟩ := step
    cases e <;> simp [valid,onlyTo,here] at check
    subst xs
    exact .done here

private theorem step (check : valid m k xs exit) (go : successor ask exit = some j)
    (tail : Trace m ask j ys) : Trace m ask k (xs ++ ys) := by
  simp only [valid,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at check
  rcases check with ⟨rfl,stay⟩ | checked
  · have := reached go stay
    subst j
    exact tail
  cases here : m k with
  | none => rw [here] at checked; contradiction
  | some ins =>
    obtain ⟨events,e⟩ := ins
    rw [here] at checked
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at checked
    rcases checked with ⟨rfl,rfl | jump⟩
    · exact .step here go tail
    cases e with
    | jump next =>
      have same : j = next := reached go jump
      subst j
      exact .step here rfl tail
    | _ => contradiction

def Correct (p : Program) (t : Table) (emit : Events α) (tag : Nat → Nat) (m : Machine α) :=
  ∀ i events exit, fromProgram p t emit i = some (events,exit) →
    valid m (tag i) events (rename tag exit) = true

theorem preserve (checked : Correct p t emit tag m) (h : Trace (fromProgram p t emit) ask i xs) :
    Trace m ask (tag i) xs := by
  induction h with
  | done here => exact done (checked _ _ _ here)
  | step here go _ tail => exact step (checked _ _ _ here) (renamed tag go) tail

theorem agree {fuel : Nat} (checked : Correct p t emit tag m)
    (h : Trace (fromProgram p t emit) ask i xs) (sim : execute m ask fuel (tag i) = some ys) :
    xs = ys :=
  (preserve checked h).unique (traced sim)

def checkedAt (ps : Chunks) (t : Table) (emit : Events α) (tag : Nat → Nat)
    (m : Machine α) (i : Nat) :=
  match read ps i with
  | some (some b) =>
    match t.row? i with
    | none => false
    | some row => valid m (tag i) (emit i row) (rename tag b.exit)
  | _ => true

theorem checked {ps : Chunks}
    (h : ∀ i, i < (flatten ps).size → checkedAt ps t emit tag m i = true) :
    Correct (flatten ps) t emit tag m := by
  intro i events exit entry
  cases here : (flatten ps)[i]? with
  | none => simp [fromProgram,here] at entry
  | some block =>
    have good := h i (Array.getElem?_eq_some_iff.mp here).choose
    rw [checkedAt,at_block,here] at good
    cases block with
    | none => simp [fromProgram,here] at entry
    | some b =>
      cases row : t.row? i with
      | none => simp [fromProgram,here,row] at entry
      | some xs =>
        simp [fromProgram,here,row] at entry
        cases entry.1
        cases entry.2
        simpa [row] using good

end Observe.Contract
