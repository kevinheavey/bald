import Straight
import PartialLoop

/-! Items, first parts and searches of slices, for loops that return. -/
open Aeneas Aeneas.Std Result PartialLoop
namespace SliceParts

theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- An item of a slice, if it is there. -/
theorem got_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

/-- If those that pass come first, their number says which they are. -/
theorem first_ones {α : Type} (P : α → Bool) : ∀ (l : List α), l.Pairwise (fun a b => P b = true → P a = true) → ∀ (i : Nat) (h : i < l.length), P l[i] = decide (i < l.countP P)
  | [], _, i, h => by simp at h
  | a :: l, order, i, h => by
    obtain ⟨one,rest⟩ := List.pairwise_cons.mp order
    rw [List.countP_cons]
    cases pa : P a with
    | false =>
      have none_ : ∀ b ∈ l, P b = false := fun b m => by
        cases pb : P b with
        | false => rfl
        | true => rw [one b m pb] at pa; cases pa
      rw [List.countP_eq_zero.mpr fun b m => by simp [none_ b m]]
      cases i with
      | zero => simp [pa]
      | succ i => simp [none_ _ (List.getElem_mem _)]
    | true =>
      cases i with
      | zero => simp [pa]
      | succ i => simpa using first_ones P l rest i (by simpa using h)

/-- How many pass, if they come first. -/
theorem part_ok {α C : Type} {pred : core.ops.function.FnMut C α Bool} {s : Slice α} {c : C} {cut : Nat} (within : cut ≤ s.val.length)
    (tests : ∀ i (h : i < s.val.length), pred.call_mut c s.val[i] = ok (decide (i < cut),c)) : Gives (core.slice.Slice.partition_point pred s c) fun i => i.val = cut := by
  obtain ⟨n,run,nv⟩ := Straight.result (core.slice.Slice.partition_point.spec pred s c cut within tests)
  intro i go
  obtain rfl : i = n := by simpa using go.symm.trans run
  exact nv

/-- A search in a sorted list finds what is there. -/
theorem search_ok (l : Slice Std.U64) (x : Std.U64) (sorted : l.val.Pairwise fun a b => a.val ≤ b.val) :
    Gives (core.slice.Slice.binary_search core.cmp.OrdU64 l x) fun r => (∃ i, r = .Ok i) ↔ x ∈ l.val := by
  have low := first_ones (fun y : Std.U64 => decide (y.val < x.val)) l.val (sorted.imp fun h => by simp only [decide_eq_true_eq]; omega)
  have high := first_ones (fun y : Std.U64 => decide (y.val ≤ x.val)) l.val (sorted.imp fun h => by simp only [decide_eq_true_eq]; omega)
  have le : l.val.countP (fun y => decide (y.val < x.val)) ≤ l.val.countP fun y => decide (y.val ≤ x.val) :=
    List.countP_mono_left fun y _ => by simp only [decide_eq_true_eq]; omega
  have run := core.slice.Slice.binary_search_by.eq (core.slice.Slice.binary_search.compare core.cmp.OrdU64) l x _ _ le List.countP_le_length fun i h => by
    have a := low i h
    have b := high i h
    simp only [decide_eq_decide] at a b
    change (do let c ← ok (compare l.val[i].val x.val); ok (c,x)) = _
    simp only [bind_tc_ok]
    split_ifs with c d
    · rw [Nat.compare_eq_lt.mpr (a.mpr c)]
    · rw [Nat.compare_eq_eq.mpr (by have := b.mpr d; have := mt a.mp c; omega)]
    · rw [Nat.compare_eq_gt.mpr (by have := mt b.mp d; omega)]
  intro r go
  obtain rfl := show _ = r by simpa using run.symm.trans go
  unfold core.slice.Slice.binary_search_by.answer
  split_ifs with some_
  · refine ⟨fun _ => ?_,fun _ => ⟨_,rfl⟩⟩
    have h : l.val.countP (fun y => decide (y.val < x.val)) < l.val.length := Nat.lt_of_lt_of_le some_ List.countP_le_length
    have a := low _ h
    have b := high _ h
    simp only [decide_eq_decide,Nat.lt_irrefl,iff_false] at a
    simp only [decide_eq_decide] at b
    have e : l.val[l.val.countP fun y => decide (y.val < x.val)] = x := UScalar.eq_of_val_eq (by have := b.mpr some_; omega)
    exact e ▸ List.getElem_mem h
  · refine ⟨fun ⟨_,no⟩ => (by cases no),fun m => ?_⟩
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
    have a := low i h
    have b := high i h
    simp only [decide_eq_decide,Nat.lt_irrefl,false_iff] at a
    simp only [decide_eq_decide,Nat.le_refl,true_iff] at b
    omega

#print axioms first_ones
#print axioms search_ok
end SliceParts
