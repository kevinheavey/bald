import DriverInputGroupsRanks
import DriverInputGroupsGuards

/-! Observe stores through the mutable reference produced by enumerate.
This projection is intentionally limited to direct ULLBC assignments.
Aliasing, iterator laws, callee effects and discriminant/value semantics
are outside normal control. Each successful row represents One; keep the
entire error payload on the other arm. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas.Control Control_bald_input Control_bald_input_expansion_group
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def stores (pc : Nat) : List String :=
  match fn_groups[pc]? with
  | some (some b) => b.ops.filterMap fun op =>
    match op with
    | .assign dest src => if dest = "(*_135)" then some src else none
    | _ => none
  | _ => []

theorem storeSites :
    stores 204 = ["move _155"] ∧ stores 298 = ["move _268"] ∧
    (kept true).flatMap stores = [] ∧ (kept false).flatMap stores = [] := by
  decide +kernel

variable {E A : Type}

def isOne : Except E A → Bool
  | .ok _ => true
  | .error _ => false

/-- Replay the actual replacement stores with arbitrary replacement
values. The identity follows from the extracted path, even if either
possible retry would have produced a different object or error. -/
def replay (rhs : String → Except E A) (g : Except E A) (word : List Nat) :=
  (word.flatMap stores).foldl (fun _ src => rhs src) g

theorem unchanged (rhs : String → Except E A) {g : Except E A} {word}
    (h : Returns fn_groups (row (isOne g)) word) : replay rhs g word = g := by
  rw [(scan _ _).mp h]
  unfold replay
  cases g with
  | ok a => rw [isOne,storeSites.2.2.1]; rfl
  | error e => rw [isOne,storeSites.2.2.2]; rfl

/-- There is exactly one admitted normal word per yielded row. An
arbitrary, position-dependent retry payload cannot change that row. -/
theorem preserved (gs : List (Except E A)) (rhs : Nat → String → Except E A) :
    ∃ words, List.Forall₂ (fun g w => Returns fn_groups (row (isOne g)) w) gs words ∧
      ∀ ws, List.Forall₂ (fun g w => Returns fn_groups (row (isOne g)) w) gs ws →
        ws = words ∧ (gs.zip ws).zipIdx.map (fun ((g,w),i) => replay (rhs i) g w) = gs := by
  refine ⟨gs.map (fun g => kept (isOne g)),?_,?_⟩
  · rw [List.forall₂_map_right_iff,List.forall₂_same]
    exact fun g _ => (scan _ _).mpr rfl
  · intro ws h
    have same : ws = gs.map (fun g => kept (isOne g)) := by
      induction h with
      | nil => rfl
      | cons head _ ih => rw [List.map_cons,(scan _ _).mp head,ih]
    refine ⟨same,?_⟩
    clear same
    generalize 0 = k
    induction h generalizing k with
    | nil => rfl
    | cons head _ ih =>
      rw [List.zip_cons_cons,List.zipIdx_cons,List.map_cons]
      exact congrArg₂ List.cons (unchanged _ head) (ih _)

#print axioms storeSites
#print axioms unchanged
#print axioms preserved
end LinkReference.Equivalence.DriverProductionRoot.Groups
