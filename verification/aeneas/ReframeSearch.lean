import ReframeOrder
import ReframeCmp

/-! The linear scan and binary partition search return the same section,
including across gaps, coincident bounds and empty trailing spans. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

abbrev linear := Layout.offset.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1SectionBool
abbrev partition := large_section.closure.Insts.CoreOpsFunctionFnMutTupleShared2SectionBool

theorem scan (xs : Slice Section) (q : OldOffset) :
    ∃ tail, core.slice.iter.IteratorSliceIter.find linear ⟨xs,0⟩ q =
      ok (xs.val.find? (hit q),tail) := by
  have agrees (s : Section) : linear.call_mut q s = ok (hit q s,q) := by
    by_cases le : s.old.start.val ≤ q.val <;>
      simp [Layout.offset.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1SectionBool.call_mut,
        earlier,before,le,hit]
  exact ⟨_,core.slice.iter.IteratorSliceIter.find_eq linear q (hit q) agrees xs 0 xs.val rfl⟩

/-- WAS1. Compare the selected section itself with a linear oracle. -/
theorem search (xs : Slice Section) (ordered : Ordered xs.val) (q : OldOffset) :
    large_section xs q = ok (xs.val.find? (hit q)) := by
  obtain ⟨k,len,all,eq⟩ := boundary xs.val ordered q
  have law (i) (hi : i < xs.val.length) :
      partition.call_mut q xs.val[i] = ok (decide (i < k),q) := by
    simp [large_section.closure.Insts.CoreOpsFunctionFnMutTupleShared2SectionBool.call_mut,
      earlier,all i hi]
  obtain ⟨j,run,idx⟩ := returned (core.slice.Slice.partition_point.spec partition xs q k len law)
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Section) xs j =
      ok xs.val[k]? := by rw [← idx]; rfl
  unfold large_section
  rw [run,bind_ok,get,bind_ok,← eq]
  cases xs.val[k]? with
  | none => rfl
  | some s =>
    simp [core.option.Option.filter,
      large_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1SectionBool.call_once,
      earlier,Option.filter,started]

#print axioms scan
#print axioms search

end Wasm.Reframe
