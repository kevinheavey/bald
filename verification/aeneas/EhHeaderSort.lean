import ElfReplaceEh
import ParLaws
import Straight

/-! A replaced `.eh_frame_hdr` lists its functions by address, whatever the schedule of the sort. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhHeaderSort

abbrev Row := Std.U64 × Std.U64

/-- A row is before another by its address, then by the place of its FDE. -/
def before (a b : Row) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

private theorem order (rows : List Row) : bald_par.sort.Order (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64).cmp rows before := by
  have part (x y : Std.U64) : core.cmp.OrdU64.cmp x y = ok (compare x.val y.val) := rfl
  have pair (a b : Row) : (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64).cmp a b =
      ok (if a.1.val = b.1.val then compare a.2.val b.2.val else compare a.1.val b.1.val) := by
    change core.tuple.OrdPair.cmp _ _ a b = _
    simp only [core.tuple.OrdPair.cmp]
    rcases Nat.lt_trichotomy a.1.val b.1.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,Nat.ne_of_lt h]
    · simp [h]
    · simp [Nat.compare_eq_gt.mpr h,Nat.ne_of_gt h]
  refine ⟨fun a _ b _ => ⟨_,pair a b,?_⟩,?_,?_⟩
  · unfold before
    split <;> rw [Nat.compare_eq_lt,decide_eq_true_iff] <;> omega
  · intro a _ b _
    simp only [before,decide_eq_true_iff,decide_eq_false_iff_not]; omega
  · intro a _ b _ c _
    simp only [before,decide_eq_false_iff_not]; omega

/-- The rows in order are encoded, and every schedule finds the same order. -/
theorem header_sorted (frames : Frames) (frame_address address : Std.U64) (rows : alloc.vec.Vec Row)
    (collected : append_header_entries frames frame_address (alloc.vec.Vec.new Row) = ok (.Ok (),rows)) :
    ∃ sorted : Slice Row, sorted.val.Perm rows.val ∧ (sorted.val.Pairwise fun a b => before b a = false) ∧
      ∀ par, header par frames frame_address address = encode_header sorted frame_address address := by
  have view : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨sorted,_,perm,sorts⟩ := ParLaws.unstable_ok (order (alloc.vec.Vec.deref rows).val)
  refine ⟨sorted,view ▸ perm,sorts,fun par => ?_⟩
  obtain ⟨out,run,perm',sorts'⟩ := ParLaws.unstable_ok (order (alloc.vec.Vec.deref rows).val)
  have same : out = sorted := by
    refine Slice.ext _ _ ((perm'.trans perm.symm).eq_of_pairwise ?_ sorts' sorts)
    intro a b _ _ h k
    simp only [before,decide_eq_false_iff_not] at h k
    exact Prod.ext (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega))
  subst same
  have sorted_run : bald_par.Par.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) par
      (alloc.vec.Vec.deref rows) = ok out := run
  have back : alloc.vec.Vec.deref ⟨out⟩ = out := Slice.ext _ _ (Slice.from_val _ _)
  unfold header
  refine (Straight.pass collected _).trans ?_
  simp only [uncurry,core.result.Result.ok,core.option.Try.branch,bind_ok,alloc.vec.Vec.as_mut_slice,sorted_run,back]

/-- Without the rows there is no header. -/
theorem header_refused (par : bald_par.Par) (frames : Frames) (frame_address address : Std.U64) (rows : alloc.vec.Vec Row)
    (cause : bald_failure.Failure) (refused : append_header_entries frames frame_address (alloc.vec.Vec.new Row) = ok (.Err cause,rows)) :
    header par frames frame_address address = ok none := by
  unfold header
  refine (Straight.pass refused _).trans ?_
  simp only [uncurry,core.result.Result.ok,core.option.Try.branch,bind_ok]
  rfl

#print axioms header_sorted
#print axioms header_refused
end EhHeaderSort
