import LoopRounds
import MergeEnds

/-! How the grouped route divides the sections of a link into batches, and a
batch into groups. Neither leaves a section out or takes one twice. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The ends of consecutive ranges, none of them empty, from 0 to `n`. -/
structure Bounds (l : List Std.Usize) (n : Nat) : Prop where
  first : ∃ s, l[0]? = some s ∧ s.val = 0
  rising : l.Pairwise fun a b => a.val < b.val
  last : ∃ e, l.getLast? = some e ∧ e.val = n

theorem Bounds.snoc {l : List Std.Usize} {n : Nat} (h : Bounds l n) {e : Std.Usize} (lt : n < e.val) : Bounds (l ++ [e]) e.val := by
  obtain ⟨s,first,zero⟩ := h.first
  obtain ⟨m,last,eq⟩ := h.last
  refine ⟨⟨s,?_,zero⟩,?_,⟨e,by simp,rfl⟩⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1]; exact first
  · refine List.pairwise_append.mpr ⟨h.rising,List.pairwise_singleton _ _,fun a ma b mb => ?_⟩
    rw [List.mem_singleton] at mb
    subst mb
    obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [List.mem_append,List.mem_singleton] at ma
    rcases ma with ma | rfl
    · have := (List.pairwise_append.mp h.rising).2.2 a ma m (List.mem_singleton.mpr rfl)
      omega
    · omega

/-- Each number below `n` is in one range. -/
theorem Bounds.covers {l : List Std.Usize} {n : Nat} (h : Bounds l n) {i : Nat} (lt : i < n) :
    ∃ (k : Nat) (a b : Std.Usize), l[k]? = some a ∧ l[k+1]? = some b ∧ a.val ≤ i ∧ i < b.val := by
  obtain ⟨s,first,zero⟩ := h.first
  obtain ⟨e,last,eq⟩ := h.last
  have go : ∀ (l : List Std.Usize) (s : Std.Usize), l[0]? = some s → s.val ≤ i → l.getLast? = some e →
      ∃ (k : Nat) (a b : Std.Usize), l[k]? = some a ∧ l[k+1]? = some b ∧ a.val ≤ i ∧ i < b.val := by
    intro l
    induction l with
    | nil => intro s h; simp at h
    | cons x l ih =>
      intro s hs le hl
      cases l with
      | nil => simp at hs hl; subst hs; subst hl; omega
      | cons y l =>
        simp at hs
        subst hs
        by_cases below : i < y.val
        · exact ⟨0,x,y,rfl,rfl,le,below⟩
        · obtain ⟨k,a,b,one,two,rest⟩ := ih y rfl (by omega) (by simpa using hl)
          exact ⟨k+1,a,b,by simpa using one,by simpa using two,rest⟩
  exact go l s first (by omega) last

/-- The ranges are in order, so no number is in two of them. -/
theorem Bounds.length {l : List Std.Usize} {n : Nat} (h : Bounds l n) : l.length ≤ n + 1 := by
  obtain ⟨e,last,eq⟩ := h.last
  have go : ∀ (l : List Std.Usize) (e : Std.Usize), l.Pairwise (fun a b => a.val < b.val) → l.getLast? = some e → l.length ≤ e.val + 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro e _ h; simp at h
    | append_singleton l x ih =>
      intro e rising last
      simp at last
      subst last
      obtain ⟨one,_,two⟩ := List.pairwise_append.mp rising
      rcases List.eq_nil_or_concat l with rfl | ⟨l',y,rfl⟩
      · simp
      · have := ih y one (by simp)
        have := two y (by simp) x (List.mem_singleton.mpr rfl)
        simp only [List.length_append,List.length_singleton] at *
        omega
  rw [← eq]
  exact go l e h.rising last

theorem group_bytes : Returns GROUP_BYTES := by
  unfold GROUP_BYTES
  exact ⟨_,Straight.shl _ _ (by decide)⟩

theorem batch_bytes : ∃ n, BATCH_BYTES = ok n ∧ n.val = 2^27 := by
  unfold BATCH_BYTES
  have bits : (UScalarTy.Usize).numBits = System.Platform.numBits := rfl
  refine ⟨_,Straight.shl _ _ ⟨by decide,by rcases System.Platform.numBits_eq with h | h <;> rw [bits,h] <;> decide⟩,?_⟩
  change ((128#usize : Std.Usize).bv <<< (20#i32 : Std.I32).toNat).toNat = _
  rw [BitVec.toNat_shiftLeft]
  have val : (128#usize : Std.Usize).bv.toNat = 128 := rfl
  rw [val,show (20#i32 : Std.I32).toNat = 20 by decide,bits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem next_some {T : Type} (s : Slice T) (i : Nat) (c c' : Std.Usize) {x : T} (here : s.val[i]? = some x) (add : c + 1#usize = ok c') :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,i⟩,c⟩ = ok (some (c,x),⟨⟨s,i+1⟩,c'⟩) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
  have h : i < s.len.val := lt
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_left h,bind_ok,bind_tc_ok,add]
  rw [← eq]
  rfl

private theorem next_none {T : Type} (s : Slice T) (i : Nat) (c : Std.Usize) (over : ¬ i < s.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,i⟩,c⟩ = ok (none,⟨⟨s,i⟩,c⟩) := by
  have h : ¬ i < s.len.val := over
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_right h,bind_ok,bind_tc_ok]
  rfl

/-- `scan_reusing` gives each range to a worker, which scans its sections. -/
theorem group_bounds_sound (files : Slice (bald_input_types.ObjectFile (σ := σ))) (inputs : Slice bald_input_types.InputSectionId) (sizes : List Std.U64)
    (size : ∀ (i : Nat) s, inputs.val[i]? = some s → ∃ z, section_size files s = ok z ∧ sizes[i]? = some z)
    (room : (sizes.map (·.val)).sum ≤ Std.U64.max) (few : inputs.val.length < Std.Usize.max) :
    Ends (group_bounds files inputs) fun r => Bounds r.val inputs.val.length := by
  unfold group_bounds
  refine (push_returns (v := alloc.vec.Vec.with_capacity Std.Usize 8#usize) (x := 0#usize) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)).step fun b put => ?_
  have put := pushed b put
  have put : b.val = [0#usize] := by simpa [alloc.vec.Vec.with_capacity] using put
  have start : Bounds b.val 0 := by rw [put]; exact ⟨⟨_,rfl,rfl⟩,List.pairwise_singleton _ _,⟨_,rfl,rfl⟩⟩
  refine Ends.step (mid := fun it => it = ⟨inputs,0⟩) ⟨_,rfl,rfl⟩ fun _ eq => ?_
  subst eq
  refine Ends.step (mid := fun it => it = ⟨⟨inputs,0⟩,0#usize⟩) ⟨_,by unfold core.iter.traits.iterator.Iterator.enumerate.trait_default; rfl,rfl⟩ fun _ eq => ?_
  subst eq
  refine Ends.step (mid := fun r => Bounds r.1.val r.2.val ∧ r.2.val ≤ inputs.val.length) ?_ fun r ⟨h,le⟩ => ?_
  · unfold group_bounds_loop
    refine Ends.loops
      (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter bald_input_types.InputSectionId) × alloc.vec.Vec Std.Usize × Std.Usize × Std.U64 =>
        ∃ k, x.1.iter = ⟨inputs,k⟩ ∧ x.1.count.val = k ∧ k ≤ inputs.val.length ∧ Bounds x.2.1.val x.2.2.1.val ∧ x.2.2.1.val ≤ k ∧
          x.2.2.2.val ≤ ((sizes.take k).map (·.val)).sum) (fun x => inputs.val.length - x.1.iter.i) ?_
      ⟨0,rfl,rfl,Nat.zero_le _,start,Nat.le_refl _,by simp⟩
    rintro ⟨⟨it,count⟩,bounds,start,bytes⟩ ⟨k,rfl,number,within,h,le,total⟩
    dsimp only at number h le total
    dsimp only [uncurry]
    unfold group_bounds_loop.body
    by_cases lt : k < inputs.val.length
    · obtain ⟨s,here⟩ : ∃ s, inputs.val[k]? = some s := ⟨_,List.getElem?_eq_getElem lt⟩
      obtain ⟨z,run,at_⟩ := size k s here
      have grown : ((sizes.take (k+1)).map (·.val)).sum = ((sizes.take k).map (·.val)).sum + z.val := by
        rw [List.take_add_one,at_]; simp
      have most : ((sizes.take (k+1)).map (·.val)).sum ≤ (sizes.map (·.val)).sum := by
        conv => rhs; rw [← List.take_append_drop (k+1) sizes]
        rw [List.map_append,List.sum_append]; omega
      obtain ⟨c,run1,wraps1,sum1⟩ := Straight.plusSize count 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
      obtain ⟨n,run2,wraps2,sum2⟩ := Straight.plus64 bytes z (by omega)
      obtain ⟨limit,run3⟩ := group_bytes
      have sum1 : c.val = k + 1 := by rw [sum1,number]; rfl
      simp only [next_some _ _ _ _ here run1,uncurry,run1,wraps1,run,run2,wraps2,run3,lift,bind_ok]
      split
      · refine (push_returns (by have := h.length; omega)).step fun b' put => ?_
        have put := pushed b' put
        refine Ends.ret ⟨⟨k+1,rfl,sum1,lt,?_,Nat.le_of_eq sum1,Nat.zero_le _⟩,by dsimp only; omega⟩
        dsimp only
        rw [put]
        exact h.snoc (by omega)
      · exact Ends.ret ⟨⟨k+1,rfl,sum1,lt,h,Nat.le_succ_of_le le,by dsimp only; omega⟩,by dsimp only; omega⟩
    · simp only [next_none _ _ _ lt,uncurry,bind_ok]
      exact Ends.ret ⟨h,Nat.le_trans le within⟩
  · obtain ⟨b',e⟩ := r
    dsimp only at h le ⊢
    have len : (Slice.len inputs).val = inputs.val.length := by simp
    simp only [uncurry]
    split
    · rename_i ne
      have ne : e.val ≠ inputs.val.length := by simpa using ne
      obtain ⟨v,ran⟩ := push_returns (v := b') (x := Slice.len inputs) (by have := h.length; omega)
      have put : v.val = b'.val ++ [Slice.len inputs] := pushed v ran
      refine ⟨v,ran,?_⟩
      dsimp only
      rw [put,← len]
      exact h.snoc (by rw [len]; omega)
    · rename_i eq
      have eq : e.val = inputs.val.length := by simpa using eq
      exact Ends.ret (eq ▸ h)

/-- A batch ends behind its start, so `dedup_in_batches` gets to the last section, and the next one starts there. -/
theorem batch_end_sound (data : Slice (Slice Std.U8)) (start : Std.Usize) (lt : start.val < data.val.length)
    (room : (data.val.map fun s => s.val.length).sum ≤ Std.Usize.max) :
    Ends (batch_end data start) fun r => start.val < r.val ∧ r.val ≤ data.val.length ∧
      (((data.val.take (r.val - 1)).drop start.val).map fun s => s.val.length).sum < 2^27 := by
  unfold batch_end batch_end_loop
  have len : (Slice.len data).val = data.val.length := by simp
  refine Ends.loops
    (fun x : core.ops.range.Range Std.Usize × Std.Usize => x.1.end = Slice.len data ∧ start.val ≤ x.1.start.val ∧ x.1.start.val ≤ data.val.length ∧
      x.2.val = (((data.val.take x.1.start.val).drop start.val).map fun s => s.val.length).sum ∧ x.2.val < 2^27) (fun x => data.val.length - x.1.start.val) ?_
    ⟨rfl,Nat.le_refl _,Nat.le_of_lt lt,by simp [List.drop_take],(by decide : 0 < 2^27)⟩
  rintro ⟨⟨at_,stop⟩,bytes⟩ ⟨rfl,from_,within,total,few⟩
  dsimp only at from_ within total few
  dsimp only [uncurry]
  unfold batch_end_loop.body
  by_cases more : at_.val < (Slice.len data).val
  · obtain ⟨next,number,run⟩ := LoopRounds.number at_ (Slice.len data) more
    rw [len] at more
    obtain ⟨s,got_⟩ := read_slice more
    have here := at_slice s got_
    have grown : (((data.val.take (at_.val+1)).drop start.val).map fun s => s.val.length).sum = (((data.val.take at_.val).drop start.val).map fun s => s.val.length).sum + s.val.length := by
      rw [List.take_add_one,here,List.drop_append_of_le_length (by rw [List.length_take]; omega)]; simp
    have most : (((data.val.take (at_.val+1)).drop start.val).map fun s => s.val.length).sum ≤ (data.val.map fun s => s.val.length).sum :=
      (((List.drop_sublist _ _).trans (List.take_sublist _ _)).map fun s : Slice Std.U8 => s.val.length).sum_le_sum fun _ _ => Nat.zero_le _
    have size : (Slice.len s).val = s.val.length := by simp
    obtain ⟨n,run1,wraps1,sum1⟩ := Straight.plusSize bytes (Slice.len s) (by omega)
    obtain ⟨m,run2,wraps2,sum2⟩ := Straight.plusSize at_ 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; have := data.property; omega)
    have sum2 : m.val = at_.val + 1 := sum2
    obtain ⟨limit,run3,value⟩ := batch_bytes
    simp only [run,bind_ok,uncurry,got_,run1,wraps1,run2,wraps2,run3,lift,bind_ok]
    split
    · exact Ends.ret ⟨by omega,by omega,by rw [sum2,Nat.add_sub_cancel,← total]; exact few⟩
    · rename_i less_
      have less_ : n.val < 2^27 := by rw [← value]; simpa [UScalar.le_equiv] using less_
      exact Ends.ret ⟨⟨rfl,by dsimp only; omega,by dsimp only; omega,by dsimp only; rw [number]; omega,less_⟩,by dsimp only; omega⟩
  · refine Ends.step ⟨_,LoopRounds.noNumber at_ (Slice.len data) more,rfl⟩ fun x eq => ?_
    subst eq
    have all_ : at_.val = data.val.length := by omega
    refine Ends.ret ⟨by rw [len]; exact lt,by rw [len],Nat.lt_of_le_of_lt ?_ few⟩
    rw [total,len,all_]
    exact (((List.take_sublist_take_left (Nat.sub_le _ 1)).drop start.val).map fun s : Slice Std.U8 => s.val.length).sum_le_sum fun _ _ => Nat.zero_le _

#print axioms group_bounds_sound
#print axioms Bounds.covers
#print axioms batch_end_sound
end bald_layout_bin_merge_dedup
