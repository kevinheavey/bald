import MachoDriverSelection
import IteratorStream
import LoopRounds
import Straight

/-! The functions that make lists of numbers for `extract` and `ordered::extract`. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
namespace MachoNumberLists
set_option linter.unusedSimpArgs false

variable {N I F : Type} {iter : core.iter.traits.iterator.Iterator I N} {fn : core.ops.function.Fn F N (Option Std.Usize)}

/-- **The numbers of names,** in the order of the names. -/
theorem numbers_from {number : F} {g : N → Option Std.Usize} (tells : ∀ n, fn.call number n = ok (g n)) {ns : List N} {it : I} (read : Reads iter.next it ns) :
    ∀ v : alloc.vec.Vec Std.Usize, v.val.length + ns.length ≤ Std.Usize.max → ∃ w, lists.numbers_loop iter fn it number v = ok w ∧ w.val = v.val ++ ns.filterMap g := by
  induction read with
  | @nil it j stop =>
    intro v _
    refine ⟨v,?_,by simp⟩
    rw [lists.numbers_loop,loop.eq_def]
    simp only [lists.numbers_loop.body,stop,bind_ok,bind_tc_ok,uncurry]
  | @cons it j n ns step _ ih =>
    intro v small
    simp only [List.length_cons] at small
    have go : ∀ v1, lists.numbers_loop.body iter fn number it v = ok (.cont (j,v1)) → lists.numbers_loop iter fn it number v = lists.numbers_loop iter fn j number v1 := by
      intro v1 h
      rw [lists.numbers_loop,loop.eq_def]
      simp only [h,bind_ok]; rfl
    cases h : g n with
    | none =>
      obtain ⟨w,run,eq⟩ := ih v (by omega)
      exact ⟨w,(go v (by simp only [lists.numbers_loop.body,step,tells,h,bind_ok,bind_tc_ok,uncurry])).trans run,by rw [eq]; simp [List.filterMap_cons,h]⟩
    | some i =>
      obtain ⟨v1,push,ev⟩ := Straight.result (alloc.vec.Vec.push_spec v i (by omega))
      obtain ⟨w,run,eq⟩ := ih v1 (by rw [ev]; simp; omega)
      exact ⟨w,(go v1 (by simp only [lists.numbers_loop.body,step,tells,h,push,bind_ok,bind_tc_ok,uncurry])).trans run,by rw [eq,ev]; simp [List.filterMap_cons,h]⟩

/-- **All lists, one after the other.** -/
theorem join_is {iter : core.iter.traits.iterator.Iterator I (Slice Std.Usize)} {ls : List (Slice Std.Usize)} {it : I} (read : Reads iter.next it ls) :
    ∀ v : alloc.vec.Vec Std.Usize, v.val.length + (ls.flatMap (·.val)).length ≤ Std.Usize.max → ∃ w, lists.join iter v it = ok w ∧ w.val = v.val ++ ls.flatMap (·.val) := by
  unfold lists.join
  induction read with
  | @nil it j stop =>
    intro v _
    refine ⟨v,?_,by simp⟩
    rw [lists.join_loop,loop.eq_def]
    simp only [lists.join_loop.body,stop,bind_ok,bind_tc_ok,uncurry]
  | @cons it j s ls step _ ih =>
    intro v small
    simp only [List.flatMap_cons,List.length_append] at small
    obtain ⟨v1,more,ev⟩ : ∃ v1, alloc.vec.Vec.extend_from_slice core.clone.CloneUsize v s = ok v1 ∧ v1.val = v.val ++ s.val :=
      Straight.result (alloc.vec.Vec.extend_from_slice_spec _ v s (fun _ _ => rfl) (by omega))
    obtain ⟨w,run,eq⟩ := ih v1 (by rw [ev,List.length_append]; omega)
    refine ⟨w,?_,by rw [eq,ev]; simp⟩
    rw [← run,lists.join_loop,loop.eq_def]
    simp only [lists.join_loop.body,step,more,bind_ok,bind_tc_ok,uncurry]; rfl
/-- **The first member of a name,** unless a library hides it. -/
theorem shown_is (d : Std.Usize) (hidden : Bool) : ∃ r, lists.shown d hidden = ok r ∧ r.val = if hidden then Std.Usize.max else d.val := by
  cases hidden
  · exact ⟨d,rfl,rfl⟩
  · exact ⟨core.num.Usize.MAX,rfl,by simp⟩

/-- **The places after the last `count` files moved to the front.** -/
theorem members_first_is (eager count : Std.Usize) (s : Slice Std.Usize) (small : ∀ i ∈ s.val, i.val < eager.val → i.val + count.val ≤ Std.Usize.max) :
    ∃ v, lists.members_first s eager count = ok v ∧ v.val.map (·.val) = s.val.map fun i => if i.val < eager.val then i.val+count.val else i.val-eager.val := by
  have go : ∀ (l : List Std.Usize) (k : Nat) (v : alloc.vec.Vec Std.Usize), s.val.drop k = l → v.val.length = k → (∀ i ∈ l, i.val < eager.val → i.val + count.val ≤ Std.Usize.max) →
      ∃ w, lists.members_first_loop ⟨s,k⟩ eager count v = ok w ∧ w.val.map (·.val) = v.val.map (·.val) ++ l.map fun i => if i.val < eager.val then i.val+count.val else i.val-eager.val := by
    intro l
    induction l with
    | nil =>
      intro k v at_ _ _
      refine ⟨v,?_,by simp⟩
      rw [lists.members_first_loop]
      exact LoopRounds.last (by simp [lists.members_first_loop.body,LoopRounds.noItem s k at_])
    | cons i l ih =>
      intro k v at_ len small
      obtain ⟨item,rest,_⟩ := LoopRounds.item s k i l at_
      have room : k < s.val.length := by
        by_contra c; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
      have fits := s.property
      obtain ⟨j,step,step',jv⟩ : ∃ j, (i.val < eager.val → i + count = ok j ∧ Std.Usize.wrapping_add i count = j) ∧ (¬ i.val < eager.val → i - eager = ok j ∧ Std.Usize.wrapping_sub i eager = j) ∧
          j.val = if i.val < eager.val then i.val+count.val else i.val-eager.val := by
        by_cases c : i.val < eager.val
        · obtain ⟨j,a,b,jv⟩ := Straight.plusSize i count (small i (by simp) c)
          exact ⟨j,fun _ => ⟨a,b⟩,fun h => absurd c h,by rw [ite_eq_left c]; exact jv⟩
        · obtain ⟨j,a,b,jv⟩ := Straight.minusSize i eager (by omega)
          exact ⟨j,fun h => absurd h c,fun _ => ⟨a,b⟩,by rw [ite_eq_right c]; exact jv⟩
      obtain ⟨v1,push,ev⟩ := Straight.result (alloc.vec.Vec.push_spec v j (by omega))
      obtain ⟨w,run,eq⟩ := ih (k+1) v1 rest (by rw [ev]; simp [len]) (fun a ha => small a (List.mem_cons_of_mem _ ha))
      refine ⟨w,?_,by rw [eq,ev]; simp [jv]⟩
      rw [← run,lists.members_first_loop,loop.eq_def]
      have lt : (i < eager) ↔ i.val < eager.val := Iff.rfl
      by_cases c : i.val < eager.val
      · obtain ⟨a,b⟩ := step c
        simp only [lists.members_first_loop.body,item,lt,c,ite_true,a,b,push,bind_ok,bind_tc_ok,uncurry]; rfl
      · obtain ⟨a,b⟩ := step' c
        simp only [lists.members_first_loop.body,item,lt,c,ite_false,a,b,push,bind_ok,bind_tc_ok,uncurry]; rfl
  obtain ⟨w,run,eq⟩ := go s.val 0 (.with_capacity Std.Usize s.len) (by simp) (by simp [alloc.vec.Vec.with_capacity]) small
  refine ⟨w,?_,by rw [eq]; simp [alloc.vec.Vec.with_capacity]⟩
  rw [← run]
  simp only [lists.members_first,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]

#print axioms numbers_from
#print axioms join_is
#print axioms shown_is
#print axioms members_first_is
end MachoNumberLists
