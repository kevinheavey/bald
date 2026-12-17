import RelrSparseIter
import RelrSparsePlan

/-! The three loops of the production fill_relatives macro, instantiated
with a log of (slot, row) transfers. The callback's backward map stays
the identity through all three loops. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.InPlace
open decode Reader Edit core.iter.adapters alloc.vec

abbrev Log := Vec (Std.Usize × Rela)
def seen (v : Log) := v.val.map fun p => (p.1.val, p.2)

private theorem doneSlice {α : Type} (s : Slice α) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

theorem pairs (s : Slice Std.Usize) (t : Slice Rela) (i : Nat) (hs : List Std.Usize)
    (rs : List Rela) (left : s.val.drop i = hs) (right : t.val.drop i = rs)
    (v : Log) (room : v.val.length + rs.length ≤ Std.Usize.max) :
    ∃ w, sparse_fill_loop0 ⟨⟨s, i⟩, ⟨t, i⟩⟩ id v = ok (w, id) ∧
      seen w = seen v ++ (hs.map UScalar.val).zip rs := by
  induction hs generalizing i rs v with
  | nil =>
    refine ⟨v, ?_, by simp⟩
    unfold sparse_fill_loop0
    rw [loop.eq_1]
    simp [sparse_fill_loop0.body, zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, doneSlice s i left]
  | cons x hs ih =>
    have a := nextItem s i x hs left
    cases rs with
    | nil =>
      refine ⟨v, ?_, by simp⟩
      unfold sparse_fill_loop0
      rw [loop.eq_1]
      simp [sparse_fill_loop0.body, zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, a, doneSlice t i right]
    | cons y rs =>
      have b := nextItem t i y rs right
      rw [List.length_cons] at room
      obtain ⟨u, push, added⟩ := returned (Vec.push_spec v (x,y) (by omega))
      obtain ⟨w, run, eq⟩ := ih (i+1) rs (by rw [← List.drop_drop, left]; rfl)
        (by rw [← List.drop_drop, right]; rfl) u (by simp [added]; omega)
      refine ⟨w, ?_, by rw [eq]; simp [seen, added]⟩
      unfold sparse_fill_loop0 at run ⊢
      rw [loop.eq_1]
      simp [sparse_fill_loop0.body, zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        a, b,
        sparse_fill.closure_1.Insts.CoreOpsFunctionFnMutPairUsizeShared2RelaTuple.call_mut, push] at run ⊢
      exact run

private theorem plus (x y : Std.Usize) (room : x.val + y.val ≤ Std.Usize.max) :
    (x + y : Result Std.Usize) = ok (x.wrapping_add y) ∧ (x.wrapping_add y).val = x.val + y.val := by
  have eq : (x.wrapping_add y).val = x.val + y.val := by
    rw [Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)]
  have h : (x + y : Result Std.Usize) ⦃ r => r.val = x.val + y.val ⦄ := by step*
  obtain ⟨r, run, val⟩ := returned h
  exact ⟨run.trans (congrArg ok (UScalar.eq_of_val_eq (val.trans eq.symm))), eq⟩

set_option linter.unusedSimpArgs false in
theorem extra (s : Slice Rela) (start count : Std.Usize) (i : Nat) (rs : List Rela)
    (tail : s.val.drop i = rs) (v : Log) (room : v.val.length + rs.length ≤ Std.Usize.max)
    (bound : start.val + count.val + rs.length ≤ Std.Usize.max) :
    ∃ w, sparse_fill_loop1 ⟨⟨s, i⟩, count⟩ id start v = ok (w, id) ∧
      seen w = seen v ++ (List.range' (start.val + count.val) rs.length).zip rs := by
  induction rs generalizing count i v with
  | nil =>
    refine ⟨v, ?_, by simp⟩
    unfold sparse_fill_loop1
    rw [loop.eq_1]
    simp [sparse_fill_loop1.body, enumerate.IteratorEnumerate.next, doneSlice s i tail]
  | cons y rs ih =>
    have a := nextItem s i y rs tail
    rw [List.length_cons] at room bound
    obtain ⟨inc, val⟩ := plus count 1#usize (by simp; omega)
    obtain ⟨add, pos⟩ := plus start count (by omega)
    obtain ⟨u, push, added⟩ := returned (Vec.push_spec v (start.wrapping_add count,y) (by omega))
    simp only [show (1#usize).val = 1 by simp] at val
    obtain ⟨w, run, eq⟩ := ih (count.wrapping_add 1#usize) (i+1)
      (by rw [← List.drop_drop, tail]; rfl) u (by simp [added]; omega) (by omega)
    refine ⟨w, ?_, by rw [eq]; simp [seen, added, pos, val, List.range', Nat.add_assoc]⟩
    unfold sparse_fill_loop1 at run ⊢
    rw [loop.eq_1]
    simp [sparse_fill_loop1.body, enumerate.IteratorEnumerate.next,
      a, inc, add, lift,
      sparse_fill.closure_1.Insts.CoreOpsFunctionFnMutPairUsizeShared2RelaTuple.call_mut, push] at run ⊢
    exact run

abbrev testDst := sparse_fill.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3Shared1UsizeBool
noncomputable abbrev testSrc := sparse_fill.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool
abbrev revIt := core.iter.traits.iterator.IteratorRev
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
abbrev sliceIt := core.iter.traits.iterator.IteratorSliceIter Std.Usize

theorem destinations (s : Slice Std.Usize) (n : Std.Usize) :
    Yields (filter.Filter.next sliceIt testDst) ⟨⟨s, 0⟩, n⟩
      ((s.val.map UScalar.val).filter fun i => decide (i < n.val)) :=
  filtered sliceIt testDst n _ (by intro x; rfl) (sliceStream s 0 s.val rfl)

theorem sources (v : Vec Std.Usize) (n hi : Std.Usize)
    (sorted : (v.val.map UScalar.val).Pairwise (· < ·)) :
    Yields (filter.Filter.next revIt testSrc) ⟨⟨⟨n, hi⟩⟩, v⟩
      ((List.range' n.val (hi.val - n.val)).reverse.filter fun i => !decide (i ∈ v.val.map UScalar.val)) := by
  refine filtered revIt testSrc v _ ?_ (backwards n hi)
  intro x
  have asc : v.val.Pairwise (fun a b => a.val < b.val) := List.pairwise_map.mp sorted
  simp [Vec.deref, sparse_fill.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool.call_mut,
    core.slice.Slice.binary_search, asc]
  split <;> simp_all [core.result.Result.is_err]

theorem donors (s : Slice Rela) (n : Std.Usize) {dst src : List Nat} {rows : List (Nat × Rela)}
    {holes last} (v : Log)
    (d : Yields (filter.Filter.next sliceIt testDst) holes dst)
    (supply : Yields (filter.Filter.next revIt testSrc) last src)
    (okRows : Sparse.donate (fun j => s.val[j]?) dst src = some rows)
    (room : v.val.length + dst.length ≤ Std.Usize.max) :
    ∃ w, sparse_fill_loop2 id id holes id s n v last = ok (some (n,w)) ∧
      seen w = seen v ++ rows := by
  induction d generalizing last src v rows with
  | nil stop =>
    simp [Sparse.donate] at okRows
    refine ⟨v, ?_, by simp [← okRows]⟩
    unfold sparse_fill_loop2
    rw [loop.eq_1]
    simp [sparse_fill_loop2.body, stop]
  | @cons h ht x xs step tail ih =>
    cases supply with
    | nil => simp [Sparse.donate] at okRows
    | @cons donor dt y ys next rest =>
      simp only [Sparse.donate, Option.bind_eq_bind] at okRows
      cases get : s.val[y.val]? with
      | none => simp [get] at okRows
      | some r =>
        cases recEq : Sparse.donate (fun j => s.val[j]?) xs ys with
        | none => simp [get, recEq] at okRows
        | some rs =>
          simp [get, recEq] at okRows
          subst rows
          rw [List.length_cons] at room
          obtain ⟨u, push, added⟩ := returned (Vec.push_spec v (x,r) (by omega))
          obtain ⟨w, run, eq⟩ := ih u rest recEq (by simp [added]; omega)
          refine ⟨w, ?_, by rw [eq]; simp [seen, added]⟩
          unfold sparse_fill_loop2 at run ⊢
          rw [loop.eq_1]
          simp [sparse_fill_loop2.body, step, next, core.option.Try.branch,
            sparse_fill.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionRela.call,
            core.slice.Slice.get, core.option.Option.copied, get,
            sparse_fill.closure_1.Insts.CoreOpsFunctionFnMutPairUsizeShared2RelaTuple.call_mut,
            push] at run ⊢
          exact run

end Relr.Extracted.InPlace
