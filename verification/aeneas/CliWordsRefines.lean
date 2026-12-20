import CliWords
import IteratorStream

/-! The parser buffers one word, either a joined operand or a word
declined by an optional operand. Consumption is through the first EOF. -/
open Aeneas Aeneas.Std Result bald_args_spelling
open core.iter.traits.iterator IteratorStream

namespace CliWords.Extracted

variable {I T C : Type} (it : Iterator I Str)

abbrev advance := ArgumentCursor.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next it

def cursor : Iterator (ArgumentCursor I) Str := { next := advance it }

theorem new (i : I) (lld : Bool) :
    ArgumentCursor.new it i lld = ok ⟨i, none, lld⟩ := rfl

theorem buffered (i : I) (lld : Bool) (w : Str) :
    advance it ⟨i, some w, lld⟩ = ok (some w, ⟨i, none, lld⟩) := rfl

theorem next (i j : I) (lld : Bool) (w : Option Str) (h : it.next i = ok (w, j)) :
    advance it ⟨i, none, lld⟩ = ok (w, ⟨j, none, lld⟩) := by
  simp [advance, ArgumentCursor.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next,
    core.option.Option.take, h]

theorem contents (c : ArgumentCursor I) (ws : List Str) (h : Reads it.next c.rest ws) :
    Reads (cursor it).next c (c.value.toList ++ ws) := by
  obtain ⟨i, val, lld⟩ := c
  change Reads it.next i ws at h
  have base : Reads (cursor it).next ⟨i, none, lld⟩ ws := by
    induction h with
    | nil stop => exact .nil (next it _ _ _ _ stop)
    | cons step _ ih => exact .cons (next it _ _ _ _ step) ih
  cases val with
  | none => exact base
  | some w => exact .cons (buffered it i lld w) base

variable (test : core.ops.function.FnOnce C Str (Option T)) (f : C)

theorem exhausted (c d : ArgumentCursor I) (endOfInput : advance it c = ok (none, d)) :
    ArgumentCursor.next_if_map it test c f = ok (none, d) := by
  simp [ArgumentCursor.next_if_map, endOfInput, core.option.Try.branch, core.option.FromResidual.from_residual]

theorem claimed (c d : ArgumentCursor I) (w : Str) (value : T)
    (step : advance it c = ok (some w, d)) (yes : test.call_once f w = ok (some value)) :
    ArgumentCursor.next_if_map it test c f = ok (some value, d) := by
  simp [ArgumentCursor.next_if_map, step, core.option.Try.branch, yes, core.option.Option.is_none]

theorem declined (c d : ArgumentCursor I) (w : Str)
    (step : advance it c = ok (some w, d)) (no : test.call_once f w = ok none) :
    ArgumentCursor.next_if_map it test c f = ok (none, { d with value := some w }) := by
  simp [ArgumentCursor.next_if_map, step, core.option.Try.branch, no, core.option.Option.is_none]

/-- A failed claim restores the *whole* stream. This includes the case
where the word was itself already buffered, and arbitrarily many repeats. -/
theorem restore (c : ArgumentCursor I) (w : Str) (ws : List Str)
    (input : Reads (cursor it).next c (w :: ws)) (no : test.call_once f w = ok none) :
    ∃ d, ArgumentCursor.next_if_map it test c f = ok (none, d) ∧
      Reads (cursor it).next d (w :: ws) := by
  cases input with
  | @cons _ d _ _ step rest =>
    have empty : d.value = none := by
      change advance it c = ok (some w, d) at step
      rcases c with ⟨i, val, lld⟩
      cases val with
      | some v =>
        rw [buffered] at step
        simp at step
        exact step.2 ▸ rfl
      | none =>
        cases h : it.next i <;>
          simp [advance, ArgumentCursor.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next,
            core.option.Option.take, h] at step
        grind
    refine ⟨_, declined it test f _ _ _ step no, .cons ?_ rest⟩
    change advance it { d with value := some w } = _
    rw [buffered]
    simp [← empty]

end CliWords.Extracted
