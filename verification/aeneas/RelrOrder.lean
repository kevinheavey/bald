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

private theorem prefixOf {T F : Type} (p : T → Bool) (xs : List T)
    (fn : core.ops.function.FnMut F T Bool) (c : F)
    (run : ∀ x, fn.call_mut c x = ok (p x, c))
    (len : (xs.filter p ++ xs.filter (fun x => !p x)).length ≤ Std.Usize.max) :
    core.slice.Slice.partition_point fn
        (Slice.from (xs.filter p ++ xs.filter (fun x => !p x)) len) c =
      ok (Usize.ofNatCore (xs.filter p).length (by rw [List.length_append] at len; scalar_tac)) := by
  let s := Slice.from (xs.filter p ++ xs.filter (fun x => !p x)) len
  have le : (xs.filter p).length ≤ s.val.length := by simp [s]
  have split (i : Nat) (hi : i < s.val.length) :
      fn.call_mut c s.val[i] = ok (decide (i < (xs.filter p).length), c) := by
    rw [run]
    by_cases h : i < (xs.filter p).length
    · simp only [s, Slice.from_val, List.getElem_append_left h, decide_eq_true h]
      rw [(List.mem_filter.mp (List.getElem_mem h)).2]
    · have right : i - (xs.filter p).length < (xs.filter fun x => !p x).length := by
        simp [s] at hi
        omega
      have miss := (List.mem_filter.mp (List.getElem_mem right)).2
      simp only [s, Slice.from_val, List.getElem_append_right (by omega : (xs.filter p).length ≤ i)]
      simp [h]
      simpa using miss
  exact core.slice.Slice.partition_point.search_eq fn s c _ le split 0 s.val.length
    (by simp) (Nat.zero_le _) (by simpa)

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
  have pa : relrPure key k := by
    unfold relrPure; rw [a]; intro x
    simp [Ordered.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut, first]
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne]
  have pb : ∀ x, pred.call_mut k x = ok (first k x, k) := by intro x; rfl
  have cmp : ∀ x y, core.cmp.impls.OrdBool.cmp x y = ok (compare x y) := by intros; rfl
  have len : (stableRows k s.val).length ≤ Std.Usize.max := by rw [Residual.length]; exact s.property
  unfold key at a pa
  unfold pred at pb
  unfold Ordered.new
  simp only [alloc.slice.Slice.sort_by_key, RelrSort.sort, relrBoolSort]
  simp only [a, Bool.not_not, pa, cmp, true_and, forall_const]
  unfold stableRows at len
  rw [dite_eq_left len]
  simp only [bind_ok, Residual.prefixOf (first k) s.val _ _ pb len, WP.spec_ok, Ordered.prefix, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  simp [stableRows, List.slice, Slice.length]

#print axioms orderedRows
end Relr.Extracted
