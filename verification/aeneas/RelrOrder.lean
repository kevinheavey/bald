import RelrReplay

/-! The stable relative prefix of the whole-table RELA writer. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode

namespace Residual

def first (k : Std.U32) (r : Rela) : Bool := decide (r.kind = k)

def stableRows (k : Std.U32) (xs : List Rela) :=
  xs.filter (first k) ++ xs.filter (fun x => !first k x)

theorem length (k : Std.U32) (xs : List Rela) : (stableRows k xs).length = xs.length := by
  unfold stableRows
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : first k x <;> simp [h] at * <;> omega

private theorem prefixOf (p : Rela → Bool) (xs : List Rela) :
    let ys := xs.filter p ++ xs.filter (fun x => !p x)
    ys.takeWhile p = xs.filter p ∧ ys.filter p = xs.filter p := by
  have a (ys : List Rela) : (ys.filter (fun x => !p x)).takeWhile p = [] := by
    induction ys with
    | nil => rfl
    | cons x ys ih => cases h : p x <;> simp [h, ih]
  have b (ys : List Rela) :
      (ys.filter p ++ xs.filter (fun x => !p x)).takeWhile p = ys.filter p := by
    induction ys with
    | nil => simp [a]
    | cons x ys ih => cases h : p x <;> simp [h, ih]
  exact ⟨b xs, by simp [List.filter_filter]⟩

abbrev key := Ordered.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool
abbrev pred := Ordered.new.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool

end Residual
open Residual

theorem orderedRows (s : Slice Rela) (k : Std.U32) :
    Ordered.new s k ⦃ out =>
      out.2.val = stableRows k s.val ∧ out.1.records = out.2 ∧
      out.1.prefix ⦃ p => p.val = s.val.filter (first k) ⦄ ⦄ := by
  have a : relrKey key k = fun x => !first k x := by
    funext x
    simp [relrKey, Ordered.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut,
      first, bne_iff_ne]
    exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩
  have b : relrKey pred k = first k := by
    funext x
    simp [relrKey, Ordered.new.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut, first]
  have pa : relrPure key k := by
    unfold relrPure; rw [a]; intro x
    simp [Ordered.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut, first]
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne]
  have pb : relrPure pred k := by unfold relrPure; rw [b]; intro x; rfl
  have cmp : ∀ x y, core.cmp.impls.OrdBool.cmp x y = ok (compare x y) := by intros; rfl
  have len : (stableRows k s.val).length ≤ Std.Usize.max := by rw [Residual.length]; exact s.property
  have ⟨t, f⟩ := Residual.prefixOf (first k) s.val
  unfold key at a pa
  unfold pred at b pb
  unfold Ordered.new
  simp only [alloc.slice.Slice.sort_by_key, RelrSort.sort, relrBoolSort]
  simp only [a, Bool.not_not, pa, cmp, true_and, forall_const]
  unfold stableRows at len
  rw [dite_eq_left len]
  simp only [bind_ok, core.slice.Slice.partition_point, pb, b, Slice.from_val, t, f, and_self,
    ite_true, WP.spec_ok, Ordered.prefix, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  simp [stableRows, List.slice, Slice.length]

#print axioms orderedRows
end Relr.Extracted
