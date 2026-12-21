import LinkReferenceRiscVRelax

/-! Recover shortening opportunities exposed by a later widening.
Try one site at a time in input address order. Every trial reflows
alignment, widens any invalid choices and checks all the final fields.
Require a strict improvement in optional savings and no loss after
alignment, so mutually dependent range boundaries cannot oscillate. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan

structure Solution where
  choices : List Edit
  edits : List Edit
  output : Job

abbrev Solve := List Edit → ResultOf Solution

def Edit.alternatives (e : Edit) : List Edit :=
  if e.kept == 2 && e.site.width == 8 then [e,{e with kept := 4}]
  else if e.kept == 0 && compressible e.site then [e,{e with kept := 2, lows := []}]
  else [e]

def alternatives (available : List Edit) :=
  let order := fun (a b : Edit) => a.site.owner < b.site.owner ||
    (a.site.owner == b.site.owner && a.site.offset ≤ b.site.offset)
  (available.mergeSort order).flatMap Edit.alternatives

def substitute (choices : List Edit) (e : Edit) :=
  e :: choices.filter fun f => e.site.owner != f.site.owner || e.site.offset != f.site.offset

/-- An edit can become possible after changing another site. Try both
the shortest form and an intermediate form when the ISA permits it. -/
def trial (solve : Solve) (budget : Nat) (current : Solution) (e : Edit) : Option Solution := do
  let choices := substitute current.choices e
  guard (0 < e.saving && saving current.choices < saving choices)
  let other ← (solve choices).toOption
  guard (saving current.choices < saving other.choices && saving other.choices ≤ budget &&
    saving current.edits ≤ saving other.edits)
  return other

def improvement (solve : Solve) (available : List Edit) (current : Solution) : Option Solution :=
  if saving current.choices ≥ saving available then none
  else (alternatives available).findSome? (trial solve (saving available) current)

theorem improves {solve available current next}
    (ok : improvement solve available current = some next) :
    saving current.choices < saving next.choices ∧ saving next.choices ≤ saving available ∧
    saving current.edits ≤ saving next.edits ∧ ∃ e ∈ alternatives available, 0 < e.saving ∧
      solve (substitute current.choices e) = .ok next := by
  unfold improvement at ok
  split at ok
  · cases ok
  obtain ⟨e,mem,step⟩ := List.exists_of_findSome?_eq_some ok
  simp [trial,guard] at step
  split at step <;> try contradiction
  rename_i good
  cases h : solve (substitute current.choices e) with
  | error => simp [h,Except.toOption] at step
  | ok result =>
    simp [h,Except.toOption] at step
    split at step <;> try contradiction
    rename_i better
    cases step
    exact ⟨better.1.1,better.1.2,better.2,e,mem,good.1,h⟩

def optimize (solve : Solve) (available : List Edit) (current : Solution) : Solution :=
  match _h : improvement solve available current with
  | none => current
  | some next => optimize solve available next
termination_by saving available - saving current.choices
decreasing_by
  obtain ⟨larger,bound,_⟩ := improves _h
  omega

/-- An unhinted branch or data relocation can invalidate an optimistic
layout. In that case try the unshortened input before reporting failure.
Mandatory alignment is still required in every plan. -/
def optimizeFrom (solve : Solve) (available : List Edit) : ResultOf Solution :=
  match solve available with
  | .ok best => .ok (optimize solve available best)
  | .error reason =>
    if available.isEmpty then .error reason
    else match solve [] with
      | .ok original => .ok (optimize solve available original)
      | .error _ => .error reason

end LinkReference.RiscV
