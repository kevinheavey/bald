import RelrRelaRead
import RelrSparseWrite

/-! Both scans of the old table follow ascending indices. In-range reads
succeed. The two partitions of the incoming slice retain their input order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.InPlace
open decode Reader Edit Replay Mixed alloc.vec Dual.Compact
open core.iter.traits.iterator core.iter.adapters.filter core.iter.range

private theorem filterRange {I P T : Type} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (state : Std.Usize → I) (p : P) (get : Nat → T) (test : Nat → Bool) (endPos : Std.Usize)
    (next : ∀ i j : Std.Usize, i.val < endPos.val → j.val = i.val + 1 →
      it.next (state i) = ok (some (get i.val), state j))
    (stop : it.next (state endPos) = ok (none, state endPos))
    (call : ∀ i : Std.Usize, i.val < endPos.val → pred.call_mut p (get i.val) = ok (test i.val, p))
    (i : Std.Usize) (k : Nat) (acc : List T) (len : i.val + k = endPos.val) :
    FromIteratorVec.iterToList (IteratorFilter it pred) ⟨state i, p⟩ acc =
      ok (acc.reverse ++ ((List.range' i.val k).filter test).map get) := by
  induction k generalizing i acc with
  | zero =>
    have same : i = endPos := UScalar.val_eq_imp _ _ (by omega)
    subst i
    have done : (IteratorFilter it pred).next ⟨state endPos, p⟩ = ok (none, ⟨state endPos, p⟩) := by
      simp only [Filter.next]
      rw [loop.eq_1]
      simp [stop]
    rw [FromIteratorVec.iterToList.eq_1, done, bind_ok]
    simp
  | succ k ih =>
    obtain ⟨j, hj, _⟩ := nextIndex i endPos (by omega)
    have step := next i j (by omega) hj
    have value := call i (by omega)
    have more : j.val + k = endPos.val := by omega
    cases take : test i.val with
    | true =>
      have yes : (IteratorFilter it pred).next ⟨state i, p⟩ = ok (some (get i.val), ⟨state j, p⟩) := by
        simp only [Filter.next]
        rw [loop.eq_1]
        simp [step, value, take]
      rw [FromIteratorVec.iterToList.eq_1, yes, bind_ok]
      simpa [hj, List.range', take] using ih j (get i.val::acc) more
    | false =>
      have no : (IteratorFilter it pred).next ⟨state i, p⟩ = (IteratorFilter it pred).next ⟨state j, p⟩ := by
        simp only [Filter.next]
        rw [loop.eq_1]
        simp [step, value, take]
      rw [FromIteratorVec.iterToList.eq_1, no, ← FromIteratorVec.iterToList.eq_1]
      simpa [hj, List.range', take] using ih j acc more

private abbrev predIn := incoming.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelaBool

theorem incomingEq (s : Slice Rela) (k : Std.U32) :
    incoming s k ⦃ a b => a.val = s.val.filter (Residual.first k) ∧
      b.val = s.val.filter (fun x => !Residual.first k x) ⦄ := by
  have key : relrKey predIn k = Residual.first k := by
    funext x
    simp [relrKey, incoming.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelaBool.call_mut,
      Residual.first]
  have pureKey : relrPure predIn k := by unfold relrPure; rw [key]; intro x; rfl
  simp [incoming, core.slice.Slice.iter, Iterator.partition.default, pureKey, key]

#print axioms incomingEq

variable {G : Type} (fn : GoneFn G) (g : G) (gone : Std.U64 → Bool)
  (correct : ∀ x, fn.call g x = ok (gone x))

private abbrev goes := sparse_holes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool fn
private abbrev read := sparse_others.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRela fn
private abbrev keep := sparse_others.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool fn
private abbrev indicesIt := IteratorRange StepUsize

-- Multiplication is a bind only in the checked translation.
include correct in
set_option linter.unusedSimpArgs false in
private theorem goesEq (s : Bytes) (i : Std.Usize) (inside : i.val < s.val.length / 24) :
    (goes fn).call_mut (s, g) i = ok (gone (readRow s (i.val * 24)).offset, (s, g)) := by
  have mx := s.property
  obtain ⟨a, b⟩ := timesSize i 24#usize (by simp; omega)
  simp [sparse_holes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool.call_mut,
    sparse_holes.closure_1.Insts.CoreOpsFunctionFnTupleShared4UsizeBool.call,
    sparse_holes.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionRela.call,
    sparse_holes.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleRelaBool.call_once,
    core.option.Option.is_none_or, RELA_SIZE, lift, a, readAt, b,
    show i.val * 24 + 24 ≤ s.val.length by omega, correct]
  rfl

private theorem advance (i j n : Std.Usize) (lt : i.val < n.val) (eq : j.val = i.val+1) :
    indicesIt.next ⟨i, n⟩ = ok (some (idx i.val), ⟨j, n⟩) := by
  obtain ⟨x, hx, step⟩ := nextIndex i n lt
  have same : x = j := UScalar.val_eq_imp _ _ (by omega)
  simpa [idx, asScalar, same] using step

private theorem early (s : Bytes) (n : Nat) (fits : n ≤ s.val.length / 24) :
    (List.range' 0 n).filter (fun j => gone (readRow s (j*24)).offset) =
      holes (fun r => gone r.offset) 0 ((readRows s 0 s.val.length).take n) := by
  rw [← Sparse.indices]
  simp only [readRows, ← List.map_take, List.take_range, Nat.min_eq_left fits, List.length_map,
    List.length_range]
  apply List.filter_congr
  intro j hj
  have h : j < n := by simpa [List.mem_range'_1] using hj
  simp [List.getElem?_map, List.getElem?_range h]

include correct in
theorem holesEq (s : Bytes) (n : Std.Usize) (fits : n.val ≤ s.val.length / 24) :
    sparse_holes fn s n g ⦃ out =>
      out.val.map UScalar.val = holes (fun r => gone r.offset) 0 ((readRows s 0 s.val.length).take n.val) ⦄ := by
  let test := fun j => gone (readRow s (j*24)).offset
  have run := filterRange indicesIt (goes fn) (fun i => ⟨i, n⟩) (s, g) idx test n
    (fun i j => advance i j n) (endIndex n)
    (fun i hi => by rw [show idx i.val = i from asScalar i]; exact goesEq fn g gone correct s i (by omega))
    0#usize n.val [] (by simp)
  let xs := (List.range' 0 n.val).filter test
  have max := UScalar.hmax n
  have len : (xs.map idx).length ≤ Std.Usize.max := by
    rw [List.length_map]
    apply (List.length_filter_le _ _).trans
    simp
    scalar_tac
  have values : (xs.map idx).map UScalar.val = xs := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro j hj
    have h : j < n.val := by simpa [List.mem_range'_1] using (List.mem_filter.mp hj).1
    exact idxVal j (by scalar_tac)
  simp only [List.reverse_nil, List.nil_append, show (0#usize).val = 0 by rfl] at run
  simp only [sparse_holes, Iterator.filter.default, bind_ok, Iterator.collect.default,
    FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  rw [run, bind_ok, dite_eq_left len]
  rw [WP.spec_ok, Vec.from_val]
  exact values.trans (early gone s n.val fits)

#print axioms holesEq

-- As for goesEq, the other translation uses wrapping_mul.
set_option linter.unusedSimpArgs false in
private theorem readEq (s : Bytes) (i : Std.Usize) (inside : i.val < s.val.length / 24) :
    sparse_others.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRela.call_mut fn s i =
      ok (some (readRow s (i.val * 24)), s) := by
  have mx := s.property
  obtain ⟨a, b⟩ := timesSize i 24#usize (by simp; omega)
  simp [sparse_others.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRela.call_mut,
    sparse_others.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionRela.call,
    RELA_SIZE, lift, a, readAt, b, show i.val * 24 + 24 ≤ s.val.length by omega]

private abbrev restIt := IteratorFilterMap indicesIt (read fn)

include correct in
theorem othersEq (s : Bytes) (n m : Std.Usize) (fits : n.val ≤ m.val)
    (count : m.val = s.val.length / 24) :
    sparse_others fn s n m g ⦃ out =>
      out.val = survivors (fun r => gone r.offset) ((readRows s 0 s.val.length).drop n.val) ⦄ := by
  let get := fun j => readRow s (j*24)
  let test := fun j => !gone (get j).offset
  have next (i j : Std.Usize) (lt : i.val < m.val) (eq : j.val = i.val + 1) :
      (restIt fn).next ⟨⟨i, m⟩, s⟩ = ok (some (get i.val), ⟨⟨j, m⟩, s⟩) := by
    obtain ⟨x, hx, step⟩ := nextIndex i m lt
    have same : x = j := UScalar.val_eq_imp _ _ (by omega)
    subst x
    simp only [core.iter.adapters.filter_map.FilterMap.next]
    rw [loop.eq_1]
    simp [step, readEq fn s i (by omega), get]
  have stop : (restIt fn).next ⟨⟨m, m⟩, s⟩ = ok (none, ⟨⟨m, m⟩, s⟩) := by
    simp only [core.iter.adapters.filter_map.FilterMap.next]
    rw [loop.eq_1]
    simp [endIndex]
  have call (i : Std.Usize) (_ : i.val < m.val) :
      (keep fn).call_mut g (get i.val) = ok (test i.val, g) := by
    simp [sparse_others.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool.call_mut,
      test, correct]
  have run := filterRange (restIt fn) (keep fn) (fun i => ⟨⟨i, m⟩, s⟩) g get test m
    next stop call n (m.val-n.val) [] (by omega)
  simp only [List.reverse_nil, List.nil_append] at run
  have len : (((List.range' n.val (m.val-n.val)).filter test).map get).length ≤ Std.Usize.max := by
    rw [List.length_map]
    apply (List.length_filter_le _ _).trans
    rw [List.length_range']
    scalar_tac
  simp only [sparse_others, Iterator.filter_map.default, Iterator.filter.default, bind_ok,
    Iterator.collect.default, FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  rw [run, bind_ok, dite_eq_left len, WP.spec_ok, Vec.from_val]
  simp [survivors, readRows, ← List.map_drop, List.range_eq_range', List.drop_range', List.filter_map,
    count, get, test, Function.comp_def]

#print axioms othersEq
end Relr.Extracted.InPlace
