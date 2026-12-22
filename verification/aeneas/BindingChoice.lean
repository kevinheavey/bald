import ValidateBindings

/-! Visiting definitions in command order keeps the only strong one, or
the first weak one. A second strong definition fails the obligation. -/
open Aeneas Aeneas.Std Result bald_validate_bindings
namespace BindingChoice

/-- Offer each definition to the current one, stopping at a collision. -/
def visit (current : Definition) : List Definition → Result (Option Definition)
  | [] => ok (some current)
  | next :: rest => do
    let kept ← select (some current) next
    match kept with
    | none => ok none
    | some chosen => visit chosen rest

theorem first (next : Definition) : select none next = ok (some next) := rfl

theorem chosen (current : Definition) (rest : List Definition) :
    visit current rest = ok
      (match (current :: rest).filter (·.strong) with
        | [] => some current
        | [strong] => some strong
        | _ => none) := by
  induction rest generalizing current with
  | nil => cases h : current.strong <;> simp [visit,h]
  | cons next rest ih =>
    have pick : select (some current) next = ok
        (if current.strong then if next.strong then none else some current
          else if next.strong then some next else some current) := by
      cases a : current.strong <;> cases b : next.strong <;> simp [select,a,b]
    rw [visit,pick]
    cases a : current.strong <;> cases b : next.strong <;> simp [a,b,ih]
    cases rest.filter (·.strong) <;> rfl

#print axioms first
#print axioms chosen
end BindingChoice
