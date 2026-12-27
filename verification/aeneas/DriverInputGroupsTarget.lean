import DriverInputGroupsPreserve

/-! Close the target invariant across the enumerated row cuts. Check
the actual assignment labels, interpreting the single reachable RHS
move _194 as input_target().or(target) per the operand checks. An
unrecognized assignment fails this projection. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas.Control Control_bald_input Control_bald_input_expansion_group

def assigned (p : Aeneas.Control.Program) (dest : String) (pc : Nat) : List String :=
  match p[pc]? with
  | some (some b) => b.ops.filterMap fun op =>
    match op with
    | .assign d src => if d = dest then some src else none
    | _ => none
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem assignments :
    assigned fn_groups "_118" 45 = ["core::option::Option::None {  }"] ∧
    [0,1,7].flatMap (assigned fn_target "_0") = ["core::option::Option::None {  }"] ∧
    (kept true).flatMap (assigned fn_groups "_118") = ["move _194"] ∧
    (kept false).flatMap (assigned fn_groups "_118") = [] ∧
    (kept true ++ kept false).flatMap (assigned fn_groups "_113") = [] ∧
    (kept true ++ kept false).flatMap (assigned fn_groups "_115") = [] := by
  decide +kernel

theorem oneNone {word : List Nat} (h : Returns fn_target noTarget word) :
    word.flatMap (assigned fn_target "_0") = ["core::option::Option::None {  }"] := by
  rw [traces_exact (guards true).1,List.mem_singleton] at h
  rw [h]
  exact assignments.2.1

/-- Outer none means that an assignment could not be interpreted.
The inner none is Rust's absent target. -/
def update (prev : Option Bool) (word : List Nat) : Option (Option Bool) :=
  (word.flatMap (assigned fn_groups "_118")).foldlM (fun old src =>
    if src = "move _194" then some ((none : Option Bool).or old) else none) prev

variable {E A : Type}

theorem throughout {gs : List (Except E A)} {words}
    (runs : List.Forall₂ (fun g w => Returns fn_groups (row (isOne g)) w) gs words)
    (k : Nat) : (words.take k).foldlM update none = some none := by
  induction runs generalizing k with
  | nil => simp
  | @cons g w _ _ head _ ih =>
    cases k with
    | zero => simp
    | succ n =>
      have noChange : update none w = some none := by
        rw [(scan _ _).mp head]
        unfold update
        cases g with
        | ok _ => rw [isOne,assignments.2.2.1]; rfl
        | error _ => rw [isOne,assignments.2.2.2.1]; rfl
      rw [List.take_succ_cons,List.foldlM_cons,noChange]
      exact ih n

#print axioms assignments
#print axioms oneNone
#print axioms throughout
end LinkReference.Equivalence.DriverProductionRoot.Groups
