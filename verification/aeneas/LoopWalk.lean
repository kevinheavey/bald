import ResolveExtractPipeline
import ParseRun

/-! Loops that take one step for each item of an iterator, and iterators over a slice or over two in step. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_input_facts.member (LazySym)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (EntryRef)
namespace LoopWalk

theorem unroll {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) : loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
  rw [loop.eq_def]
  exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)

inductive Walk {T St : Type} (step : T → St → St → Prop) : List T → St → St → Prop
  | nil {s} : Walk step [] s s
  | cons {x xs s t u} : step x s t → Walk step xs t u → Walk step (x :: xs) s u

/-- A loop over items that has ended took one step for each. -/
theorem walk {It T St Out : Type} (left : It → List T) (out : St → Out) (step : T → St → St → Prop) {body : It × St → Result (ControlFlow (It × St) Out)}
    (one : ∀ it st r, body (it, st) = ok r → (left it = [] ∧ r = done (out st)) ∨ ∃ x xs it' st', left it = x :: xs ∧ left it' = xs ∧ step x st st' ∧ r = cont (it', st')) :
    ∀ (l : List T) {it st o}, left it = l → loop body (it, st) = ok o → ∃ st', Walk step l st st' ∧ o = out st' := by
  intro l
  induction l with
  | nil =>
    intro it st o e run
    rw [unroll] at run
    obtain ⟨r, h, run⟩ := ParseRun.bind_ok.mp run
    rcases one it st r h with ⟨_, rfl⟩ | ⟨x, xs, _, _, e', _⟩
    · exact ⟨st, .nil, (ParseRun.same run).symm⟩
    · rw [e] at e'; cases e'
  | cons x l ih =>
    intro it st o e run
    rw [unroll] at run
    obtain ⟨r, h, run⟩ := ParseRun.bind_ok.mp run
    rcases one it st r h with ⟨e', _⟩ | ⟨x', xs, it', st', e', e'', s, rfl⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'
      obtain ⟨u, w, rfl⟩ := ih e'' run
      exact ⟨u, .cons s w, rfl⟩

def items {T : Type} (it : core.slice.iter.Iter T) : List T := it.slice.val.drop it.i
theorem next_item {T : Type} (it : core.slice.iter.Iter T) : (items it = [] ∧ core.slice.iter.IteratorSliceIter.next it = ok (none, it)) ∨
    ∃ x it', items it = x :: items it' ∧ core.slice.iter.IteratorSliceIter.next it = ok (some x, it') := by
  obtain ⟨s, k⟩ := it
  unfold core.slice.iter.IteratorSliceIter.next items
  by_cases h : k < s.val.length
  · right
    rw [dite_eq_left (show k < s.len.val from h)]
    exact ⟨_, ⟨s, k + 1⟩, List.drop_eq_getElem_cons h, rfl⟩
  · left
    rw [dite_eq_right (show ¬ k < s.len.val from h)]
    exact ⟨List.drop_eq_nil_of_le (Nat.not_lt.mp h), rfl⟩

abbrev Pairs := core.iter.adapters.zip.Zip (core.slice.iter.Iter LazySym) (core.slice.iter.Iter (Option EntryRef))
def pairs (z : Pairs) : List (LazySym × Option EntryRef) := (items z.fst).zip (items z.snd)
theorem next_pair (z : Pairs) : ∃ o z', core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter LazySym)
      (core.iter.traits.iterator.IteratorSliceIter (Option EntryRef)) z = ok (o, z') ∧ ((pairs z = [] ∧ o = none) ∨ ∃ x, pairs z = x :: pairs z' ∧ o = some x) := by
  obtain ⟨a, b⟩ := z
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next pairs
  rcases next_item a with ⟨e, n⟩ | ⟨x, a', e, n⟩
  · exact ⟨_, _, (Straight.pass n _).trans rfl, .inl ⟨by rw [show items (core.iter.adapters.zip.Zip.mk a b).fst = [] from e]; rfl, rfl⟩⟩
  · rcases next_item b with ⟨e', n'⟩ | ⟨y, b', e', n'⟩
    · exact ⟨_, _, (Straight.pass n _).trans ((Straight.pass n' _).trans rfl), .inl ⟨by rw [show items (core.iter.adapters.zip.Zip.mk a b).snd = [] from e']; simp, rfl⟩⟩
    · exact ⟨_, _, (Straight.pass n _).trans ((Straight.pass n' _).trans rfl), .inr ⟨(x, y), by rw [show items (core.iter.adapters.zip.Zip.mk a b).fst = _ from e, show items (core.iter.adapters.zip.Zip.mk a b).snd = _ from e']; rfl, rfl⟩⟩

theorem zipped (symbols : Slice LazySym) (entries : Slice (Option EntryRef)) : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter LazySym)
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (Option EntryRef)) ⟨symbols, 0⟩ entries = ok (⟨⟨symbols, 0⟩, ⟨entries, 0⟩⟩ : Pairs) :=
  Straight.pass (x := (⟨entries, 0⟩ : core.slice.iter.Iter (Option EntryRef))) rfl _
#print axioms walk
end LoopWalk
