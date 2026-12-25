import MergeGroups
import LoopRounds

/-! The rows of all sections are one table, which `cut_tables` cuts into a table for each section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_merge_types bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The table of section `i`: the rows from its start to the start of the next one. -/
def TableOf (final : List MergeFrag) (starts : List Std.Usize) (i : Nat) (t : Slice MergeFrag) : Prop :=
  ∃ s e, starts[i]? = some s ∧ starts[i+1]? = some e ∧ s.val ≤ e.val ∧ e.val ≤ final.length ∧ t.val = (final.drop s.val).take (e.val - s.val)

/-- Entry `k` of a section's table is entry `s + k` of the whole one. -/
theorem TableOf.row {final : List MergeFrag} {starts : List Std.Usize} {i : Nat} {t : Slice MergeFrag} (h : TableOf final starts i t) :
    ∃ s, starts[i]? = some s ∧ ∀ (k : Nat) (row : MergeFrag), t.val[k]? = some row → final[s.val + k]? = some row := by
  obtain ⟨s,e,first,_,_,_,eq⟩ := h
  refine ⟨s,first,fun k row at_ => ?_⟩
  have small : k < e.val - s.val := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    rw [eq,List.length_take] at this
    omega
  rw [eq,List.getElem?_take_of_lt small,List.getElem?_drop] at at_
  exact at_

theorem cut_tables_sound (frags : Slice MergeFrag) (starts : Slice Std.Usize) (old : alloc.vec.Vec (Slice MergeFrag)) (some_ : 0 < starts.val.length)
    (zero : ∀ s, starts.val[0]? = some s → s.val = 0) (rising : ∀ (i : Nat) (s e : Std.Usize), starts.val[i]? = some s → starts.val[i+1]? = some e → s.val ≤ e.val)
    (inside : ∀ s ∈ starts.val, s.val ≤ frags.val.length) (fits : old.val.length + starts.val.length ≤ Std.Usize.max) :
    Ends (cut_tables frags starts old) fun r => ∃ new, r.1.val = old.val ++ new ∧ new.length + 1 = starts.val.length ∧ ∀ (i : Nat) (t : Slice MergeFrag), new[i]? = some t →
      TableOf frags.val starts.val i t := by
  unfold cut_tables
  have len : (Slice.len starts).val = starts.val.length := by simp
  have unit : (1#usize : Std.Usize).val = 1 := rfl
  obtain ⟨count,run,wraps,less⟩ := Straight.minusSize (Slice.len starts) 1#usize (by omega)
  simp only [run,wraps,lift,bind_ok]
  unfold cut_tables_loop
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × (Slice MergeFrag → alloc.vec.Vec (Slice MergeFrag) → Slice MergeFrag × alloc.vec.Vec (Slice MergeFrag)) ×
      alloc.vec.Vec (Slice MergeFrag) × Slice MergeFrag => x.1.end = count ∧ x.1.start.val ≤ count.val ∧
      (∀ s, starts.val[x.1.start.val]? = some s → x.2.2.2.val = frags.val.drop s.val) ∧ ∃ new, x.2.2.1.val = old.val ++ new ∧ new.length = x.1.start.val ∧ ∀ (i : Nat) (t : Slice MergeFrag), new[i]? = some t →
        TableOf frags.val starts.val i t) (fun x => count.val - x.1.start.val) ?_
    ⟨rfl,Nat.zero_le _,fun s at_ => by rw [zero s at_]; rfl,[],by simp,rfl,fun i t at_ => by simp at at_⟩
  rintro ⟨⟨at_,stop⟩,back,tables,rest⟩ ⟨rfl,upto,left,new,all_,many,done_⟩
  dsimp only at upto left all_ many less ⊢
  unfold cut_tables_loop.body
  by_cases more : at_.val < stop.val
  · obtain ⟨next,number,step⟩ := LoopRounds.number at_ stop more
    obtain ⟨n,run,wraps,sum⟩ := Straight.plusSize at_ 1#usize (by scalar_tac)
    have sum : n.val = at_.val + 1 := sum
    have first : starts.val[at_.val]? = some starts.val[at_.val] := List.getElem?_eq_getElem (by omega)
    have second : starts.val[at_.val+1]? = some starts.val[at_.val+1] := List.getElem?_eq_getElem (by omega)
    have up := rising _ _ _ first second
    have end_ := inside _ (List.mem_of_getElem? second)
    have get1 : Slice.index_usize starts at_ = ok starts.val[at_.val] := by simp [Slice.index_usize,first]
    have get2 : Slice.index_usize starts n = ok starts.val[at_.val+1] := by simp [Slice.index_usize,sum,second]
    obtain ⟨len_,run',wraps',size⟩ := Straight.minusSize _ _ up
    have left := left _ first
    have room : len_.val ≤ rest.val.length := by rw [left,List.length_drop]; omega
    simp only [step,bind_ok,uncurry,core.mem.take_borrowed,MutSlice.Insts.CoreDefaultDefault.default,run,wraps,get1,get2,run',wraps',lift]
    refine Ends.step (mid := fun r => r.1.1.val = rest.val.take len_.val ∧ r.1.2.val = rest.val.drop len_.val) ?_ fun r cut => ?_
    · unfold core.slice.Slice.split_at_mut
      rw [dite_eq_left (by simpa [UScalar.le_equiv] using room)]
      exact ⟨_,rfl,by simp,by simp⟩
    obtain ⟨⟨table,tail⟩,back'⟩ := r
    obtain ⟨head,tail_⟩ := cut
    dsimp only at head tail_ ⊢
    refine Ends.step (mid := fun p => p.1.val = tables.val ++ [table]) ?_ fun p put => ?_
    · unfold alloc.vec.Vec.push_borrowed
      exact (push_returns (v := tables) (x := table) (by rw [all_,List.length_append]; omega)).step fun tables' put => Ends.ret (pushed tables' put)
    obtain ⟨tables',back''⟩ := p
    dsimp only at put ⊢
    refine Ends.ret ⟨⟨rfl,by dsimp only; omega,?_,new ++ [table],by dsimp only; rw [put,all_,List.append_assoc],by dsimp only; rw [List.length_append,many,number]; rfl,?_⟩,by dsimp only; omega⟩
    · intro s here
      dsimp only at here ⊢
      rw [number,second] at here
      cases here
      rw [tail_,left,List.drop_drop]
      congr 1; omega
    · intro i t here
      by_cases lt : i < new.length
      · rw [List.getElem?_append_left lt] at here
        exact done_ i t here
      · obtain rfl : i = new.length := by
          have := (List.getElem?_eq_some_iff.mp here).1
          rw [List.length_append] at this
          simp only [List.length_cons,List.length_nil] at this
          omega
        rw [List.getElem?_append_right (le_refl _),Nat.sub_self] at here
        cases here
        rw [many]
        exact ⟨_,_,first,second,up,end_,by rw [head,left,size]⟩
  · simp only [LoopRounds.noNumber at_ stop more,bind_ok,uncurry]
    exact Ends.ret ⟨new,all_,by omega,done_⟩

#print axioms cut_tables_sound
end bald_layout_bin_merge_dedup
