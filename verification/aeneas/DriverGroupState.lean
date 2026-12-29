import DriverGroupStateOperands
import DriverGroupStateWiring

/-! A normal row of open_groups for a positional File under after=None,
no pending mode events, no script memory and One/Err results. The two
result tests use the current slot, including any newly installed error.
Directory snapshots need not be empty or constant. External semantics
still include iterator/borrow laws, filter and partition_point on ordered
directories, the resolver and expansion callbacks, and inert normal drops.
This is a projection of typed writes, not a translation of the Rust heap. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
open Aeneas.Control Control_bald_input

variable {D E I A : Type} (c : Calls D E I A)

def success : Except E A → Bool
  | .ok _ => true
  | .error _ => false

/-- Test 216 reads through the borrow after the optional target store.
Test 275 sees the refreshed snapshot. Test 299 reads after the search
store. None of these tests supplies a replacement payload. -/
def tests (i : Nat) (g : Except E A) (mid final : Change D E A) : Tail :=
  match mid.1.getD g with
  | .ok _ => .one
  | .error _ =>
    if (earlier i mid.2).isEmpty then .noDirs else .search (success (final.1.getD g))

def Step (i : Nat) (dirs : Dirs D) (g : Except E A) (e : Change D E A) : Prop :=
  let replace := (changed c i).isSome
  ∃ mid word,
    Returns fn_groups (iteration replace (tests i g mid e)) word ∧ bindings word = yielded ∧
    execute c i (none,dirs) (project (word.take (startRow replace).length)) = some mid ∧
    execute c i (none,dirs) (project word) = some e

theorem exactStep (i : Nat) (dirs : Dirs D) (g : Except E A) (e : Change D E A) :
    Step c i dirs g e ↔ e = visit c i dirs g := by
  unfold Step
  simp only [paths, exists_eq_left, borrow, true_and, List.take_left, projectStart, projectAppend,
    projectEnd, runFirst]
  have init : execute c i (none,dirs)
      (if (changed c i).isSome then block true else []) = some (first c i dirs) := by
    simpa [execute] using runFirst c i dirs []
  simp only [init, Option.some.injEq, exists_eq_left']
  simp only [tests, visit]
  cases h : (first c i dirs).1.getD g with
  | ok _ => simp only [ending, execute, Option.some.injEq]; exact eq_comm
  | error _ =>
    cases (earlier i (first c i dirs).2).isEmpty <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ending, runSearch, execute, Option.some.injEq] <;>
      exact eq_comm

theorem range (before rows after : List (Except E A)) (dirs : Dirs D)
    (out : List (Except E A) × Dirs D) :
    Walk (Step c) rows.length before.length (before ++ rows ++ after) dirs out ↔
      let r := collect (visit c) before.length dirs rows
      out = (before ++ r.1 ++ after, r.2) :=
  frame _ _ (exactStep c) before rows after dirs out

/-- A failed target resolution is not necessarily the error that
escapes. Even if the original slot was Ok, a second resolution uses the
refreshed prefix and installs its result at exactly this occurrence. -/
theorem doubleStore (before after : List (Except E A)) (g : Except E A)
    (dirs : Dirs D) (b : Bool) (err : E)
    (different : changed c before.length = some b)
    (failed : c.resolve before.length [] = .error err)
    (nonempty : earlier before.length (c.refresh before.length dirs (.error err)) ≠ [])
    (out : List (Except E A) × Dirs D) :
    let i := before.length
    let ds := c.refresh i dirs (.error err)
    let extra := earlier i ds
    let result := (c.resolve i extra).bind (c.expand i extra none)
    Walk (Step c) 1 i (before ++ [g] ++ after) dirs out ↔
      out = (before ++ [result] ++ after, c.refresh i ds result) := by
  have run := range c before [g] after dirs out
  simp only [collect, twice c _ _ g b err different failed nonempty, retry] at run
  exact run

#print axioms doubleStore
/-- Recover the direct command cut on every prefix, without supplying
any retry results or any row words. A callback could produce an arbitrary
error or change the search path if reached. -/
theorem ordinaryPrefix (groups : List (Except E A)) (k : Nat) (h : k ≤ groups.length)
    (initial : c.target = none) (out : List (Except E A) × Dirs D) :
    Walk (Step c) k 0 groups [] out ↔ out = (groups,[]) := by
  have clean (xs : List (Except E A)) (i : Nat) : collect (visit c) i [] xs = (xs,[]) := by
    induction xs generalizing i with
    | nil => rfl
    | cons g gs ih =>
      have keep := direct c i [] g (by simp [changed, initial]) rfl
      simp only [collect, keep, ih]
      rfl
  have run := range c [] (groups.take k) (groups.drop k) [] out
  simpa [clean, List.length_take, Nat.min_eq_left h] using run

#print axioms ordinaryPrefix
#print axioms exactStep
#print axioms range
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
