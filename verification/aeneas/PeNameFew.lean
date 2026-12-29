import PeNameSort
import SortFew

/-! What the model of the sort by few keys says holds of the function itself, for output sections and keys. -/
open Aeneas Aeneas.Std Result bald_pe_section_order bald_par PartialLoop
open PeNameSort (Row pairs)
namespace PeNameFew

instance : Std.TransCmp pairs := by unfold pairs; infer_instance

private theorem swapped (x y : bald_pe_write_types.OutputSectionId × Std.U64) : (pairs y x == .lt) = false ↔ (pairs x y).isLE = true := by
  rw [Std.OrientedCmp.eq_swap (cmp := pairs) (a := y) (b := x)]
  cases pairs x y <;> simp

/-- Output sections and keys have an order that Rust's operators agree with. -/
theorem laws : SortFew.Laws (Pair.Insts.CoreCmpOrd bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd core.cmp.OrdU64) fun x y => pairs x y == .lt where
  order := by
    refine ⟨fun ⟨a,b⟩ ⟨c,d⟩ => ?_,fun x y h => ?_,fun x y z h k => ?_⟩
    · have compared : core.tuple.PartialOrdPair.partial_cmp bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialOrdOutputSectionId core.cmp.PartialOrdU64 (a,b) (c,d) =
          ok (some (pairs (a,b) (c,d))) := by
        have one : bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialOrdOutputSectionId.partial_cmp a c = ok (some (compare a.val c.val)) := by
          simp [bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialOrdOutputSectionId.partial_cmp,bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd.cmp,core.cmp.impls.OrdU32.cmp]
        unfold core.tuple.PartialOrdPair.partial_cmp
        simp only [one,bind_tc_ok,pairs,compareLex,compareOn]
        cases compare a.val c.val <;> rfl
      change core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp _ _) (a,b) (c,d) = _
      unfold core.cmp.PartialOrd.lt_body
      rw [compared]
      cases h : pairs (a,b) (c,d) <;> simp [h]
    · rw [swapped,show pairs x y = .lt by simpa using h]; rfl
    · rw [swapped] at h k ⊢
      exact Std.TransCmp.isLE_trans h k
  total := fun ⟨a,b⟩ ⟨c,d⟩ h k => by
    rw [swapped] at h k
    have same := Std.OrientedCmp.isLE_antisymm (cmp := pairs) k h
    obtain ⟨x,y⟩ := compareLex_eq_eq.mp same
    exact Prod.ext (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp x)) (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp y))
  eq := fun x y => ⟨_,PeNameSort.pair_same x y,decide_eq_true_iff⟩
  ne := fun x y => by
    refine ⟨!decide (x = y),?_,by simp⟩
    change (do let same ← core.tuple.PartialEqPair.eq _ _ x y; ok (!same)) = _
    rw [PeNameSort.pair_same]
    exact bind_tc_ok _ _
  cmp := fun x y => ⟨_,PeNameSort.pairs_ok x y,by simp⟩

/-- **The model is what the function does.** -/
theorem few_ok (par : Par) (rows : Slice Row) (room : rows.val.length < Std.Usize.max) :
    Gives (_root_.bald_bucket_sort.few.sort_by_few (BuiltinCopy Row) (BuiltinCopy (bald_pe_write_types.OutputSectionId × Std.U64))
      (Pair.Insts.CoreCmpOrd bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd core.cmp.OrdU64)
      P.Insts.CoreOpsFunctionFnTupleShared0TupleInputSectionRefOutputSectionIdU64PairOutputSectionIdU64 par rows (place)) fun r =>
    ∀ v, r = some v → sort.stable (sort.keyed (Pair.Insts.CoreCmpOrd bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd core.cmp.OrdU64)
      P.Insts.CoreOpsFunctionFnTupleShared0TupleInputSectionRefOutputSectionIdU64PairOutputSectionIdU64 (place)) rows = ok v.slice :=
  SortFew.sort_by_few_stable laws _ _ (fun _ => rfl) _ par rows _ (fun a => a.2) (fun _ _ => rfl) room

#print axioms few_ok
end PeNameFew
