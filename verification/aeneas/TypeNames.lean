import Lean
open Lean Elab Tactic Meta
/-- The name of a type. -/
def Tag (_ : Type) := String
/-- Gives a type its own name. -/
elab "type_name" : tactic => do
  let goal ← getMainGoal
  let t ← whnfR (← goal.getType)
  let name ← match t.getAppArgs[0]!.getAppFn with
    | .const n _ => pure n.toString
    | _ => throwError "no name"
  goal.assign (toExpr name)
structure Zeroable (Self : Type) where
  tag : Tag Self := by type_name
structure Pod (Self : Type) where
  z : Zeroable Self
structure A where (x y : Nat)
structure B where (x y : Nat)
def A.z : Zeroable A := {
}
def B.z : Zeroable B := {
}
def A.pod : Pod A := { z := A.z }
example : (A.z.tag : String) = "A" ∧ (B.z.tag : String) = "B" := ⟨rfl,rfl⟩
/-- No assumption that `A` and `B` differ: one function reads both as asked. -/
example : ∃ read : (T : Type) → Pod T → List Nat → Option T,
    (∀ a b, read A A.pod [a,b] = some ⟨a,b⟩) ∧ ∀ a b, read B ⟨B.z⟩ [a,b] = some ⟨b,a⟩ := by
  have ab : (A.pod.z.tag : String) ≠ "B" := (by decide : ("A" : String) ≠ "B")
  have ba : ((⟨B.z⟩ : Pod B).z.tag : String) ≠ "A" := (by decide : ("B" : String) ≠ "A")
  classical
  let P (T : Type) (p : Pod T) (l : List Nat) (o : Option T) : Prop :=
    ((p.z.tag : String) = "A" → ∀ h : A = T, ∀ a b, l = [a,b] → o = some (cast h ⟨a,b⟩)) ∧
    ((p.z.tag : String) = "B" → ∀ h : B = T, ∀ a b, l = [a,b] → o = some (cast h ⟨b,a⟩))
  refine ⟨fun T p l => if h : ∃ o, P T p l o then h.choose else none,fun a b => ?_,fun a b => ?_⟩
  · have e : ∃ o, P A A.pod [a,b] o := ⟨some ⟨a,b⟩,fun _ _ _ _ h => by cases h; rfl,fun h => absurd h ab⟩
    dsimp only
    rw [dite_eq_left e]
    exact e.choose_spec.1 rfl rfl a b rfl
  · have e : ∃ o, P B ⟨B.z⟩ [a,b] o := ⟨some ⟨b,a⟩,fun h => absurd h ba,fun _ _ _ _ h => by cases h; rfl⟩
    dsimp only
    rw [dite_eq_left e]
    exact e.choose_spec.2 rfl rfl a b rfl
#print axioms A.z
