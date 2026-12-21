import OperandResolve

/-! Number diagnostics preserve the spelling stored by the last edit.
The page and maximum checks follow all number errors. A malformed
maximum and a conflict with a positive maximum cannot coincide. -/
open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

def blame (k : Operand) (word : Option Str) : Option args.Error :=
  match word with
  | none => none
  | some s => if (count s).isNone then some (.Number k s) else none

def slots (w : Words) (fixed : Bool) : List (Option args.Error) :=
  [blame .InitialHeap w.heap, blame .InitialMemory w.initial,
   blame .MaxMemory w.maximum, blame .PageSize w.page,
   if (format w).isNone then some .PageSize else none,
   if fixed && numeric 0#u64 w.maximum != 0#u64 then some .ConflictingMaximum else none]

def messages (w : Words) (fixed : Bool) := (slots w fixed).filterMap id

theorem numericError (k : Operand) (word : Option Str) :
    (blame k word).isSome = bad word := by
  cases word with
  | none => rfl
  | some s => cases h : count s <;> simp [bad, blame, h]

theorem conflict (w : Words) (fixed : Bool) :
    (cap w fixed).isNone = (fixed && numeric 0#u64 w.maximum != 0#u64) := by
  unfold cap
  generalize numeric 0#u64 w.maximum = n
  by_cases hz : n.val = 0
  · have e : n = 0#u64 := UScalar.eq_of_val_eq hz
    subst n; cases fixed <;> rfl
  · have ne : n ≠ 0#u64 := fun eq => hz (congrArg UScalar.val eq)
    cases fixed <;> simp [positive, hz, maximum, ne]

private theorem limited {T : Type} (a b c d e f : Option T) (h : c = none ∨ f = none) :
    ([a, b, c, d, e, f].filterMap id).length ≤ 5 := by
  rcases h with rfl | rfl
  · cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> simp [List.filterMap]
  · cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [List.filterMap]

theorem atMostFive (w : Words) (fixed : Bool) : (messages w fixed).length ≤ 5 := by
  apply limited
  cases h : w.maximum with
  | none => exact .inl rfl
  | some s =>
    cases hs : count s with
    | none => exact .inr (by simp [numeric, hs])
    | some _ => exact .inl (by simp [blame, hs])

theorem clean (w : Words) (fixed : Bool) :
    messages w fixed = [] ↔
      failed (flags w) = false ∧ (format w).isSome ∧ (cap w fixed).isSome := by
  have zero (k : Operand) (s : Option Str) :
      blame k s = none ↔ bad s = false := by rw [← numericError k]; simp
  simp [messages, slots, zero, failed, flags, ← conflict, and_assoc]
  intro _ _ _ _
  cases format w <;> cases cap w fixed <;> simp

#print axioms numericError
#print axioms conflict
#print axioms atMostFive
#print axioms clean

end Wasm.Operands
