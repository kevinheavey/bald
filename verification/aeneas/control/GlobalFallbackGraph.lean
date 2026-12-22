import GlobalProgress
import GlobalFallbackInputs

/-! Locate every direct assignment, general fallback, conversion to a
fast output record and write of the Result in resolve_fast. -/
open Aeneas.Control Aeneas.Control.Data Observe Observe.Contract Control_bald_layout_assign_values
namespace GlobalEffects.Fast
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

inductive Signal where
  | direct | delegate | compact | success | error | invalid
  deriving DecidableEq, Repr

def inspect (w : Write) : Option Signal :=
  match w.place with
  | "(*_5)" => some (if w.value == .use (.move "_59" .other) then .direct else .invalid)
  | "_0" => some (match GlobalEffects.watch w with
    | some .success => .success
    | some .error => .error
    | _ => .invalid)
  | _ =>
    match w.value with
    | .call name _ =>
      if name == resolver ++ "resolve_general" then some .delegate
      else if name == resolver ++ "resolve_fast::compact" then some .compact
      else none
    | _ => none

def signals : Events Signal := fun _ ws => ws.filterMap inspect
def pages := chunks% fn_fast
def actual := fromProgram fn_fast data_fn_fast signals

def first : Exit :=
  .switch (.variant "(*_4).3") [(Kind.section.name,1)] (some 70)

def label (pc : Nat) : Nat :=
  if pc = 0 then 0 else if pc ≤ 3 then 3 else if pc = 4 then 4 else if pc ≤ 6 then 6
  else if pc ≤ 10 then 10 else if pc ≤ 13 then 13 else if pc ≤ 30 then 30
  else if pc ≤ 38 then 38 else if pc ≤ 41 then 41 else if pc ≤ 43 then 62 else if pc = 44 then 44
  else if pc ≤ 55 then 81 else if pc ≤ 62 then 62 else if pc = 63 then 81
  else if pc ≤ 70 then 70 else if pc ≤ 72 then 72 else if pc = 73 then 73 else if pc = 74 then 74
  else if pc = 76 then 76 else 81

def model : Machine Signal
  | 0 => some ([], .switch (.variant "(*_4).3") [(Kind.section.name,3)] (some 70))
  | 3 => some ([], flag "_14" 4 70)
  | 4 => some ([], flag "_16" 6 70)
  | 6 => some ([], flag "_18" 10 70)
  | 10 => some ([], present "_21" 13 70)
  | 13 => some ([], flag "_30" 30 70)
  | 30 => some ([.direct], .jump 38)
  | 38 => some ([], flag "_90" 41 62)
  | 41 => some ([], attempt "_93" 62 44)
  | 44 => some ([.error], .jump 81)
  | 62 => some ([.success], .jump 81)
  | 70 => some ([.delegate], .jump 72)
  | 72 => some ([], attempt "_113" 73 76)
  | 73 => some ([.compact], .jump 74)
  | 74 => some ([.success], .jump 81)
  | 76 => some ([.error], .jump 81)
  | 81 => some ([], .ret)
  | _ => none

def supported (exit : Exit) := exit == first || accepts exit

private theorem selects (q : Tests) (exit : Exit) (ok : supported exit) :
    exit = .ret ∨ ∃ j, successor q.ask exit = some j := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · rw [eq_of_beq h]
    right
    simp only [successor,first]
    cases [ (Kind.section.name, 1) ].lookup (q.ask (.variant "(*_4).3")) <;> exact ⟨_,rfl⟩
  · exact admits q exit h

theorem original : flatten pages = fn_fast := by rfl

theorem size : (flatten pages).size = 91 := by rw [size_flatten]; decide +kernel

def compareAt := checkedAt pages data_fn_fast signals label model
theorem projected : Correct fn_fast data_fn_fast signals label model := by
  have all : (List.range 91).all compareAt = true := by decide +kernel
  rw [← original]
  apply checked
  intro i bound
  rw [size] at bound
  exact List.all_eq_true.mp all _ (List.mem_range.mpr bound)

theorem normal (q : Tests) : ∃ xs, Trace actual q.ask 0 xs := by
  have all : (List.range 91).all (progress pages data_fn_fast supported) = true := by decide +kernel
  unfold actual
  rw [← original]
  apply terminates signals _ (selects q)
  · decide +kernel
  · intro pc bound
    rw [size] at bound
    exact List.all_eq_true.mp all _ (List.mem_range.mpr bound)

theorem equivalent (q : Tests) (xs : List Signal) :
    Trace actual q.ask 0 xs ↔ Trace model q.ask 0 xs := by
  refine ⟨preserve projected,fun h => ?_⟩
  obtain ⟨ys,run⟩ := normal q
  rw [h.unique (preserve projected run)]
  exact run

#print axioms projected
#print axioms equivalent

end GlobalEffects.Fast
