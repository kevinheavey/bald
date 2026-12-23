import PairSort

/-! Merging sorted half-open ranges as `dedup_by` does it, for any number of them. -/
open Aeneas Aeneas.Std Result
open PairSort
namespace RangeMerge

set_option linter.unusedSimpArgs false

abbrev Range := Pair

def Has (x : Nat) (r : Range) : Prop := r.1.val ≤ x ∧ x < r.2.val

/-- The ranges left, given the last one, which can still grow. -/
def merge : Range → List Range → List Range
  | o, [] => [o]
  | o, r :: rs =>
    if r.1.val ≤ o.2.val then merge (o.1,core.cmp.impls.OrdU64.max o.2 r.2) rs else o :: merge r rs

theorem max_val (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by
  simp only [core.cmp.impls.OrdU64.max]
  split <;> rename_i h <;> simp at h <;> omega

/-- A closure which grows the last range over each one that it touches. -/
theorem scanned {F : Type} (inst : core.ops.function.FnMut F (Range × Range) (Bool × Range × Range)) (f : F)
    (call : ∀ r o : Range, inst.call_mut f (r,o) =
      ok (if r.1.val ≤ o.2.val then (true,r,(o.1,core.cmp.impls.OrdU64.max o.2 r.2)) else (false,r,o),f))
    (o : Range) (rs : List Range) : alloc.vec.Vec.dedup_by.scan inst f o rs = ok (merge o rs) := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    rw [alloc.vec.Vec.dedup_by.scan,merge,call]
    by_cases near : r.1.val ≤ o.2.val
    · simp only [near,ite_true,uncurry,bind_ok,bind_tc_ok]
      exact ih _
    · simp only [near,ite_false,Bool.false_eq_true,uncurry,bind_ok,bind_tc_ok,ih r]

/-- Merging keeps exactly the bytes of the ranges. -/
theorem merge_has (o : Range) (rs : List Range) (order : (o :: rs).Pairwise fun a b => a.1.val ≤ b.1.val) (x : Nat) :
    (∃ r ∈ merge o rs, Has x r) ↔ ∃ r ∈ o :: rs, Has x r := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [merge]
    split
    · rename_i near
      rw [ih (o.1,core.cmp.impls.OrdU64.max o.2 r.2) (List.pairwise_cons.mpr ⟨fun y m => first y (List.mem_cons_of_mem _ m),(List.pairwise_cons.mp rest).2⟩)]
      have start := first r (by simp)
      simp only [List.mem_cons,exists_eq_or_imp]
      rw [← or_assoc]
      refine or_congr_left ?_
      simp only [Has,max_val]
      omega
    · simp only [List.mem_cons,exists_eq_or_imp] at ih ⊢
      rw [ih r rest]

/-- A byte which no range holds lies between two of them. -/
def Apart (a b : Range) : Prop := a.2.val < b.1.val

theorem merge_apart (o : Range) (rs : List Range) (whole : ∀ r ∈ o :: rs, r.1.val ≤ r.2.val)
    (order : (o :: rs).Pairwise fun a b => a.1.val ≤ b.1.val) :
    (merge o rs).Pairwise Apart ∧ ∀ r ∈ merge o rs, o.1.val ≤ r.1.val ∧ r.1.val ≤ r.2.val := by
  induction rs generalizing o with
  | nil => simp [merge,whole o (by simp)]
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [merge]
    split
    · refine ih (o.1,core.cmp.impls.OrdU64.max o.2 r.2) ?_ (List.pairwise_cons.mpr ⟨fun y m => first y (List.mem_cons_of_mem _ m),(List.pairwise_cons.mp rest).2⟩)
      intro y m
      rcases List.mem_cons.mp m with rfl | m
      · have := whole o (by simp)
        simp only [max_val]; omega
      · exact whole y (by simp [m])
    · rename_i far
      obtain ⟨apart,bounds⟩ := ih r (fun y m => whole y (List.mem_cons_of_mem _ m)) rest
      have start := first r (by simp)
      refine ⟨List.pairwise_cons.mpr ⟨fun y m => ?_,apart⟩,fun y m => ?_⟩
      · have := (bounds y m).1
        simp only [Apart]; omega
      · rcases List.mem_cons.mp m with rfl | m
        · exact ⟨le_rfl,whole _ (by simp)⟩
        · exact ⟨start.trans (bounds y m).1,(bounds y m).2⟩

/-- A merged range is not empty if none of the ranges is. -/
theorem merge_full (o : Range) (rs : List Range) (full : ∀ r ∈ o :: rs, r.1.val < r.2.val) :
    ∀ r ∈ merge o rs, r.1.val < r.2.val := by
  induction rs generalizing o with
  | nil => simpa [merge] using full
  | cons r rs ih =>
    rw [merge]
    split
    · refine ih (o.1,core.cmp.impls.OrdU64.max o.2 r.2) fun y m => ?_
      rcases List.mem_cons.mp m with rfl | m
      · have := full o (by simp)
        simp only [max_val]; omega
      · exact full y (by simp [m])
    · intro y m
      rcases List.mem_cons.mp m with rfl | m
      · exact full _ (by simp)
      · exact ih r (fun y m => full y (List.mem_cons_of_mem _ m)) y m

/-- Ranges in address order, with a gap between any two of them. -/
def Merged (rows : List Range) : Prop := (∀ r ∈ rows, r.1.val ≤ r.2.val) ∧ rows.Pairwise Apart

/-- `dedup_by` on ranges sorted by their start. -/
theorem compacted {F : Type} (inst : core.ops.function.FnMut F (Range × Range) (Bool × Range × Range)) (f : F)
    (call : ∀ r o : Range, inst.call_mut f (r,o) =
      ok (if r.1.val ≤ o.2.val then (true,r,(o.1,core.cmp.impls.OrdU64.max o.2 r.2)) else (false,r,o),f))
    (v : alloc.vec.Vec Range) (order : v.val.Pairwise fun a b => a.1.val ≤ b.1.val) (whole : ∀ r ∈ v.val, r.1.val ≤ r.2.val) :
    ∃ out, alloc.vec.Vec.dedup_by inst v f = ok out ∧ Merged out.val ∧
      ((∀ r ∈ v.val, r.1.val < r.2.val) → ∀ r ∈ out.val, r.1.val < r.2.val) ∧
      ∀ x, (∃ r ∈ out.val, Has x r) ↔ ∃ r ∈ v.val, Has x r := by
  unfold alloc.vec.Vec.dedup_by
  split
  · rename_i none_
    refine ⟨v,rfl,?_,fun h => h,fun x => Iff.rfl⟩
    rw [none_]; exact ⟨by simp,.nil⟩
  · rename_i o rs some_
    rw [some_] at order whole
    have run := scanned inst f call o rs
    have short : (merge o rs).length ≤ Usize.max := by
      have := alloc.vec.Vec.dedup_by.scan_length inst f o rs run
      have := v.property
      rw [some_] at this
      simp only [List.length_cons] at this
      omega
    refine ⟨.from (merge o rs) short,?_,?_⟩
    · simp only [run,bind_ok,bind_tc_ok,short,dite_eq_left]
    · rw [alloc.vec.Vec.from_val,some_]
      have shape := merge_apart o rs whole order
      exact ⟨⟨fun r m => (shape.2 r m).2,shape.1⟩,merge_full o rs,merge_has o rs order⟩

end RangeMerge
