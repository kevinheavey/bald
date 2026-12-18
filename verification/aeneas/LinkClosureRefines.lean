import ElfReplaceIndex
import LinkClosureMir

open Aeneas Aeneas.Std Result bald_elf_replace_index
namespace LinkClosure.Extracted

abbrev Row := Std.U64 × Std.U32 × Std.U32

def row (x : Row) : Mir.Row := (x.1.val, x.2.1.val, x.2.2.val)

private theorem boundary (xs : List Row) (k : Nat)
    (order : xs.Pairwise (fun x y => x.1.val ≤ y.1.val)) :
    ∃ cut, cut ≤ xs.length ∧ (∀ i (hi : i < xs.length), xs[i].1.val < k ↔ i < cut) ∧
      (xs.drop cut).map row = (xs.map row).dropWhile (fun x => decide (x.1 < k)) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp order
    by_cases h : x.1.val < k
    · obtain ⟨n, hn, atn, drop⟩ := ih tail
      refine ⟨n+1, by simp [hn], ?_, ?_⟩
      · rintro (_|i) hi
        · simp [h]
        · simpa using atn i (by simpa using hi)
      · simpa [row, h] using drop
    · refine ⟨0, Nat.zero_le _, ?_, by simp [row, h]⟩
      rintro (_|i) hi
      · simp [h]
      · have hi' : i < xs.length := by simpa using hi
        have hh := le (xs[i]) (List.getElem_mem ..)
        simp only [List.getElem_cons_succ]
        omega

variable {T : Type} (read : core.convert.AsRef T (Slice Row))

abbrev Stream (T : Type) :=
  core.iter.adapters.map.Map
    (core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter Row)
      (matching.closure_1 T)) (matching.closure_2 T)

def advance : Stream T → Result (Option (Std.Usize × Std.Usize) × Stream T) :=
  core.iter.adapters.map.Map.next
    (core.iter.traits.iterator.IteratorTakeWhile
      (core.iter.traits.iterator.IteratorSliceIter Row)
      (matching.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1TupleU64U32U32Bool read))
    (matching.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TupleU64U32U32PairUsizeUsize read)

/-- Every call to next succeeds, including the final call returning None. -/
inductive Yields : Stream T → List (Nat × Nat) → Prop where
  | nil {s t} (last : advance read s = ok (none, t)) : Yields s []
  | cons {s t x y xs} (head : advance read s = ok (some (x, y), t))
      (tail : Yields t xs) : Yields s ((x.val, y.val) :: xs)

private def cursor (s : Slice Row) (i : Nat) (k : Std.U64) : Stream T :=
  ⟨⟨⟨s, i⟩, false, k⟩, ()⟩

private theorem widen (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  simp

private theorem consume (s : Slice Row) (k : Std.U64)
    (xs : List Row) (i : Nat) (remaining : s.val.drop i = xs) :
    Yields read (cursor s i k)
      (((xs.map row).takeWhile (fun x => decide (x.1 = k.val))).map
        (fun x => (x.2.1, x.2.2))) := by
  induction xs generalizing i with
  | nil =>
    have h : ¬ i < s.len := by
      have := congrArg List.length remaining
      simp at this
      change ¬ i < s.val.length
      omega
    have stop : core.slice.iter.IteratorSliceIter.next (T := Row) ⟨s, i⟩ =
        ok (none, ⟨s, i⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      exact dite_eq_right h
    refine .nil (t := cursor s i k) ?_
    simp only [advance, cursor, core.iter.adapters.map.Map.next,
      core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      stop, Bool.false_eq_true, ↓reduceIte, bind_ok]
    simp
  | cons x xs ih =>
    have h : i < s.val.length := by
      have := congrArg List.length remaining
      simp only [List.length_drop, List.length_cons] at this
      omega
    have here : s.val[i] = x := by
      have hs := congrArg List.head? remaining
      simpa [List.getElem?_eq_getElem h] using hs
    have rest : s.val.drop (i+1) = xs := by
      rw [← List.drop_drop, remaining]
      rfl
    have take : core.slice.iter.IteratorSliceIter.next (T := Row) ⟨s, i⟩ =
        ok (some x, ⟨s, i+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show i < s.len from h)]
      rw [← here]
      rfl
    have tick : advance read (cursor s i k) =
        (if x.1 = k then
          ok (some (UScalar.cast .Usize x.2.1, UScalar.cast .Usize x.2.2), cursor s (i+1) k)
        else ok (none, ⟨⟨⟨s, i+1⟩, true, k⟩, ()⟩)) := by
      simp only [advance, cursor, core.iter.adapters.map.Map.next,
        core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
        take, Bool.false_eq_true, ↓reduceIte, bind_ok]
      rcases x with ⟨a, b, c⟩
      dsimp [matching.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1TupleU64U32U32Bool.call_mut]
      split <;> simp_all [matching.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TupleU64U32U32PairUsizeUsize.call_mut, lift]
    by_cases equal : x.1.val = k.val
    · have he : x.1 = k := UScalar.eq_of_val_eq equal
      simp only [List.map_cons, List.takeWhile_cons, row, equal, decide_true, ite_true]
      rw [← widen x.2.1, ← widen x.2.2]
      refine .cons (x := UScalar.cast .Usize x.2.1) (y := UScalar.cast .Usize x.2.2)
        (t := cursor s (i+1) k) ?_ (ih (i+1) rest)
      simpa only [ite_eq_left he] using tick
    · have ne : x.1 ≠ k := fun e => equal (congrArg UScalar.val e)
      simp only [List.map_cons, List.takeWhile_cons, row, equal, decide_false, Bool.false_eq_true,
        ite_false, List.map_nil]
      refine .nil (t := ⟨⟨⟨s, i+1⟩, true, k⟩, ()⟩) ?_
      simpa only [ite_eq_right ne] using tick

theorem exact_matching (index : SortedIndex T) (k : Std.U64) (s : Slice Row)
    (view : read.as_ref index = ok s) (order : s.val.Pairwise (fun a b => a.1.val ≤ b.1.val)) :
    matching read index k ⦃ stream => Yields read stream (Mir.matching (s.val.map row) k.val) ⦄ := by
  obtain ⟨n, bound, cmp, suffix⟩ := boundary s.val k.val order
  unfold matching Mir.matching
  simp only [view, bind_ok, ← suffix]
  refine WP.spec_bind (core.slice.Slice.partition_point.spec
    (matching.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleU64U32U32Bool read)
    s k n bound ?_) ?_
  · intro i hi
    change ok (decide (s.val[i].1 < k), k) = _
    simp [cmp i hi]
  · intro pos hp
    refine WP.spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ⟨pos⟩ s (by change pos.val ≤ s.val.length; omega)) ?_
    intro rest info
    have drop : rest.val = s.val.drop n := info.1.trans (by rw [hp])
    simp only [core.slice.Slice.iter, bind_ok,
      core.iter.traits.iterator.Iterator.take_while.trait_default,
      core.iter.traits.iterator.Iterator.take_while.default,
      core.iter.traits.iterator.Iterator.map.default, WP.spec_ok]
    exact consume read rest k (s.val.drop n) 0 (by simpa using drop)

#print axioms exact_matching

end LinkClosure.Extracted
