import Aeneas

/-! Where Rust's `position` finds a byte. -/
open Aeneas Aeneas.Std Result
namespace ByteSearch

/-- Where a search for a byte ends. -/
theorem search {F : Type} (inst : core.ops.function.FnMut F Std.U8 Bool) (state : F) (c : Std.U8) (pure : ∀ b, inst.call_mut state b = ok (decide (b = c),state))
    (t : Slice Std.U8) : (∃ k it, core.slice.iter.IteratorSliceIter.position inst ⟨t,0⟩ state = ok (some k,it) ∧ k.val < t.val.length ∧
        c ∉ t.val.take k.val ∧ t.val = t.val.take k.val ++ c :: t.val.drop (k.val+1)) ∨
      (∃ it, core.slice.iter.IteratorSliceIter.position inst ⟨t,0⟩ state = ok (none,it)) ∧ c ∉ t.val := by
  have run := core.slice.iter.IteratorSliceIter.position_eq inst state (fun b => decide (b = c)) pure t
  by_cases h : t.val.findIdx (fun b => decide (b = c)) < t.val.length
  · rw [dite_eq_left h] at run
    refine .inl ⟨_,_,run,?_⟩
    have at_ := List.findIdx_getElem (w := h)
    simp only [decide_eq_true_eq] at at_
    have kv : (Usize.ofNatCore (t.val.findIdx fun b => decide (b = c)) (by have := t.property; scalar_tac)).val = t.val.findIdx fun b => decide (b = c) := by simp
    rw [kv]
    refine ⟨h,fun mem => ?_,?_⟩
    · obtain ⟨i,lt,is⟩ := List.getElem_of_mem mem
      rw [List.length_take] at lt
      have := List.not_of_lt_findIdx (p := fun b => decide (b = c)) (xs := t.val) (i := i) (by omega)
      rw [List.getElem_take] at is
      simp [is] at this
    · conv => lhs; rw [← List.take_append_drop (t.val.findIdx fun b => decide (b = c)) t.val,List.drop_eq_getElem_cons h,at_]
  · rw [dite_eq_right h] at run
    refine .inr ⟨⟨_,run⟩,fun mem => h ?_⟩
    exact List.findIdx_lt_length_of_exists ⟨c,mem,by simp⟩

/-- Two ways to cut at the first such byte are the same. -/
theorem same_cut {α : Type} {a r a' r' : List α} {c : α} (no : c ∉ a) (no' : c ∉ a') (e : a ++ c :: r = a' ++ c :: r') : a = a' ∧ r = r' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simp at e; exact ⟨rfl,e⟩
    | cons x a' => simp at e; exact absurd (List.mem_cons.mpr (.inl e.1)) no'
  | cons y a ih =>
    cases a' with
    | nil => simp at e; exact absurd (List.mem_cons.mpr (.inl e.1.symm)) no
    | cons x a' =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨p,q⟩ := ih (fun h => no (List.mem_cons_of_mem _ h)) (fun h => no' (List.mem_cons_of_mem _ h)) e.2
      exact ⟨by rw [e.1,p],q⟩

end ByteSearch
