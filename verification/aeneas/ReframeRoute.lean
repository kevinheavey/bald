import ReframeDestination

/-! Follow the actual caller through its first-section fast path, its
32-section cutoff, the section-15 pivot and both searches of the tail. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

theorem splitFirst (s : Slice Section) (a : Section) (xs : List Section) (eq : s.val = a :: xs) :
    ∃ t : Slice Section, core.slice.Slice.split_first s = ok (some (a, t)) ∧ t.val = xs := by
  unfold core.slice.Slice.split_first
  split
  · simp_all
  · rename_i b ys he
    rw [he] at eq
    cases eq
    exact ⟨_, rfl, by simp⟩

theorem pivot (v : alloc.vec.Vec Section) (long : ¬ v.len ≤ 32#usize) :
    ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Section) v 15#usize = ok s := by
  have enough : (15#usize).val < v.length := by
    simp at long ⊢
    omega
  obtain ⟨s,run,_⟩ := returned (alloc.vec.Vec.index_usize_spec v 15#usize enough)
  rw [alloc.vec.Vec.index_slice_index]
  exact ⟨s,run⟩

set_option maxHeartbeats 2000000 in
theorem resolve {m : Layout} (ordered : Ordered m.sections.val) (maps : Maps m)
    (fits : Fits m) (q : OldOffset) :
    m.offset q ⦃ v => v.map UScalar.val = answer m q ⦄ := by
  cases eq : m.sections.val with
  | nil =>
    have empty : core.slice.Slice.split_first m.sections.deref = ok none := by
      have rows : m.sections.deref.val = [] := by simpa [alloc.vec.Vec.deref] using eq
      unfold core.slice.Slice.split_first
      split <;> simp_all
    simp [Layout.offset,empty,core.option.Try.branch,core.option.FromResidual.from_residual,answer,eq]
  | cons a xs =>
    rw [eq] at ordered
    obtain ⟨t,start,rest⟩ := splitFirst m.sections.deref a xs (by simpa [alloc.vec.Vec.deref] using eq)
    rw [Layout.offset,start,bind_ok,core.option.Try.branch,bind_ok]
    change WP.spec (Aeneas.Std.bind (core.cmp.PartialOrd.lt.trait_default
      OldOffset.Insts.CoreCmpPartialOrdOldOffset q a.old.end) _) _
    rw [before,bind_ok]
    simp only [decide_eq_true_eq]
    by_cases early : q.val < a.old.end.val
    · rw [ite_eq_left early,earlier,bind_ok,core.bool.Bool.then_some,bind_ok]
      have same : (if decide (a.old.start.val ≤ q.val) then some a else none) =
          m.sections.val.find? (hit q) := by
        rw [eq,List.find?_cons,ordered.early q early]
        by_cases h : a.old.start.val ≤ q.val <;> simp [hit,h,early]
      solve_by_elim only [applyTo_eq checked maps fits q _ same,
        applyTo_eq wrapping maps fits q _ same]
    · rw [ite_eq_right early]
      have same : t.val.find? (hit q) = m.sections.val.find? (hit q) := by
        rw [eq,List.find?_cons,rest]
        simp [hit,early]
      obtain ⟨tail,linear⟩ := scan t q
      have binary := search t (rest.symm ▸ ordered.tail) q
      by_cases short : m.sections.len ≤ 32#usize
      · rw [ite_eq_left short,core.slice.Slice.iter,bind_ok,linear,bind_ok]
        solve_by_elim only [applyTo_eq checked maps fits q _ same,
          applyTo_eq wrapping maps fits q _ same]
      · obtain ⟨s,index⟩ := pivot m.sections short
        rw [ite_eq_right short,index,bind_ok,before,bind_ok]
        simp only [decide_eq_true_eq]
        by_cases front : q.val < s.old.end.val
        · rw [ite_eq_left front,core.slice.Slice.iter,bind_ok,linear,bind_ok]
          solve_by_elim only [applyTo_eq checked maps fits q _ same,
            applyTo_eq wrapping maps fits q _ same]
        · rw [ite_eq_right front,binary,bind_ok]
          solve_by_elim only [applyTo_eq checked maps fits q _ same,
            applyTo_eq wrapping maps fits q _ same]

#print axioms resolve

end Wasm.Reframe
