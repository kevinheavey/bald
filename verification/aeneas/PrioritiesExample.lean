import InitPriorities
import SectionSorts

/-! `.init_array.00100` and `.ctors.65435` have one number. -/
open Aeneas Aeneas.Std Result bald_layout_script_input_order
namespace PrioritiesExample
open InitPriorities

def digits : List Std.U8 := [48#u8,48#u8,49#u8,48#u8,48#u8]
def base : List Std.U8 := [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8]
def array : Slice Std.U8 := .from (base ++ 46#u8 :: digits) (by simp [base,digits]; scalar_tac)

theorem example_number : (∃ r, init_priority_of array = ok (some r) ∧ r.val = 100) ∧ LinkArrays.suffix (codes digits) = some 100 := by
  have some_ : digits ≠ [] := by decide
  have ds : ∀ c ∈ digits, digit c := by decide
  obtain ⟨r,run,is⟩ := number_read array base digits ⟨rfl,ds,some_⟩ (by decide)
  exact ⟨⟨r,run,is.trans (by decide)⟩,(suffix_exact digits (by decide) some_ ds (by decide)).trans (by decide)⟩

/-- `late` and `soon`, which have no number. -/
def late : Slice Std.U8 := .from [108#u8,97#u8,116#u8,101#u8] (by simp; scalar_tac)
def soon : Slice Std.U8 := .from [115#u8,111#u8,111#u8,110#u8] (by simp; scalar_tac)

theorem plain (s : Slice Std.U8) (no : 46#u8 ∉ s.val) : init_priority_of s = ok none ∧ lld_priority s = ok 65536#i64 := by
  constructor
  · obtain ⟨n,next,run,last,_,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
      init_priority_of.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
      (fun x => decide (x = 46#u8)) ⟨s,0⟩ (fun x _ => rfl)
    cases n with
    | none => simp only [init_priority_of,core.slice.Slice.iter,bind_ok,run,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some n =>
      obtain ⟨before,x,after,split,-,hit,-⟩ := last
      have there : x ∈ s.val.drop 0 := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd (of_decide_eq_true hit ▸ there) no
  · obtain ⟨n,next,run,last,_,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
      lld_priority.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
      (fun x => decide (x = 46#u8)) ⟨s,0⟩ (fun x _ => rfl)
    cases n with
    | none => simp only [lld_priority,core.slice.Slice.iter,bind_ok,run,uncurry]
    | some n =>
      obtain ⟨before,x,after,split,-,hit,-⟩ := last
      have there : x ∈ s.val.drop 0 := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd (of_decide_eq_true hit ▸ there) no

/-- SORT_BY_ALIGNMENT(SORT_BY_NAME(...)): at one alignment, the name decides. -/
theorem example_sorted : compare_sections .ByAlignmentThenName (soon,8#u64) (late,8#u64) = ok .gt := by
  obtain ⟨a,b⟩ := plain soon (by decide)
  obtain ⟨c,d⟩ := plain late (by decide)
  exact (SectionSorts.order_exact a c b d).trans (congrArg ok (by decide))

#print axioms example_number
#print axioms example_sorted
end PrioritiesExample
