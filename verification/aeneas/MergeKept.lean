import MergeClasses
import LoopEnds
import LoopRounds

/-! After the garbage collector has dropped whole sections, Bald keeps the scans of
the others. Here it finds which those are. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core bald_layout_bin_merge_names.kept bald_input_types
variable {σ : Type} [Foreign σ]

theorem unequal (a b : InputSectionId) : ∃ x, core.cmp.PartialEq.ne.trait_default InputSectionId.Insts.CoreCmpPartialEqInputSectionId a b = ok x ∧
    (x = true ↔ a ≠ b) := by
  obtain ⟨x,y⟩ := a
  obtain ⟨z,w⟩ := b
  simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,InputSectionId.Insts.CoreCmpPartialEqInputSectionId,
    InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,FileId.Insts.CoreCmpPartialEqFileId.eq,SectionId.Insts.CoreCmpPartialEqSectionId.eq,bind_ok]
  by_cases one : x = z <;> by_cases two : y = w <;> simp [one,two]

theorem at_slice_ends {α : Type} (v : Slice α) (i : Std.Usize) (lt : i.val < v.val.length) :
    Ends (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  refine Gives.ends at_slice ⟨v.val[i.val],?_,trivial⟩
  simp [Slice.index_usize,lt]

/-- The first place of this section from `from_` on, or the end. -/
theorem position_ends (all : Slice InputSectionId) (from_ : Std.Usize) (input : InputSectionId) (le : from_.val ≤ all.val.length) :
    Ends (position_from all from_ input) fun i => from_.val ≤ i.val ∧ i.val ≤ all.val.length ∧
      (∀ j, from_.val ≤ j → j < i.val → all.val[j]? ≠ some input) ∧ (i.val < all.val.length → all.val[i.val]? = some input) := by
  unfold position_from position_from_loop
  refine Ends.loops (fun i => from_.val ≤ i.val ∧ i.val ≤ all.val.length ∧ ∀ j, from_.val ≤ j → j < i.val → all.val[j]? ≠ some input)
    (fun i => all.val.length - i.val) ?_ ⟨le_refl _,le,fun j lo hi => by omega⟩
  rintro i ⟨lo,hi,before_⟩
  unfold position_from_loop.body
  dsimp only
  split
  · rename_i lt
    have lt : i.val < all.val.length := by simpa [UScalar.lt_equiv] using lt
    refine Ends.step (at_slice_ends all i lt) fun x here => ?_
    obtain ⟨other,ran,means⟩ := unequal x input
    rw [ran,bind_ok]
    by_cases eq : x = input
    · rw [ite_eq_right (fun yes => means.mp yes eq)]
      refine Ends.ret ?_
      exact ⟨lo,hi,before_,fun _ => eq ▸ here⟩
    · rw [ite_eq_left (means.mpr eq)]
      have := all.property
      obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize i 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
      have sum : z.val = i.val + 1 := sum
      simp only [run,wraps,lift,bind_ok]
      refine Ends.ret ?_
      refine ⟨⟨by omega,by omega,fun j lo' hi' at_ => ?_⟩,by omega⟩
      by_cases last : j = i.val
      · subst last
        rw [here] at at_
        exact eq (by simpa using at_)
      · exact before_ j lo' (by omega) at_
  · rename_i no
    have : ¬i.val < all.val.length := by simpa [UScalar.lt_equiv] using no
    refine Ends.ret ?_
    exact ⟨lo,hi,before_,fun lt => absurd lt this⟩

/-- These are the places of the inputs, in ascending order. -/
structure Places (all inputs : List InputSectionId) (k : Nat) (keep : List Std.Usize) (next : Nat) : Prop where
  size : keep.length = k
  each : ∀ (j : Nat) (i : Std.Usize), keep[j]? = some i → i.val < next ∧ all[i.val]? = inputs[j]? ∧ i.val < all.length
  ascending : ∀ (j l : Nat) (i m : Std.Usize), j < l → keep[j]? = some i → keep[l]? = some m → i.val < m.val

theorem after_first {α : Type} {x : α} {xs : List α} : ∀ {l : List α} {i : Nat}, (x :: xs).Sublist l → (∀ j < i, l[j]? ≠ some x) →
    l[i]? = some x → xs.Sublist (l.drop (i+1))
  | [], _, h, _, _ => by cases h
  | y :: l, 0, h, _, at_ => by
    obtain rfl : y = x := by simpa using at_
    exact h.of_cons_cons
  | y :: l, i+1, h, before_, at_ => by
    have ne : y ≠ x := fun eq => before_ 0 (Nat.zero_lt_succ _) (by simp [eq])
    cases h with
    | cons _ h => exact after_first (i := i) h (fun j lt => by simpa using before_ (j+1) (by omega)) (by simpa using at_)
    | cons_cons => exact absurd rfl ne

/-- Bald finds these inputs exactly if only others were dropped. -/
theorem kept_positions_exact (all inputs : Slice InputSectionId) : Ends (kept_positions all inputs) fun r =>
    (∀ keep, r = some keep → Places all.val inputs.val inputs.val.length keep.val all.val.length) ∧
      (inputs.val.Sublist all.val → r ≠ none) := by
  unfold kept_positions
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter inputs = ok ⟨inputs,0⟩ := rfl
  dsimp only
  rw [start,bind_ok]
  unfold kept_positions_loop
  refine Ends.loops (fun x : core.slice.iter.Iter InputSectionId × alloc.vec.Vec Std.Usize × Std.Usize => ∃ k, x.1 = ⟨inputs,k⟩ ∧
    k ≤ inputs.val.length ∧ x.2.2.val ≤ all.val.length ∧ Places all.val inputs.val k x.2.1.val x.2.2.val ∧
      (inputs.val.Sublist all.val → (inputs.val.drop k).Sublist (all.val.drop x.2.2.val)))
    (fun x => inputs.val.length - x.1.i) ?_ ⟨0,rfl,Nat.zero_le _,Nat.zero_le _,⟨by simp [alloc.vec.Vec.with_capacity],
      fun j i at_ => by simp [alloc.vec.Vec.with_capacity] at at_,fun j l i m _ at_ => by simp [alloc.vec.Vec.with_capacity] at at_⟩,
      fun h => by simpa using h⟩
  rintro ⟨it,keep,next⟩ ⟨k,rfl,within,upto,places,sub⟩
  dsimp only at upto places sub
  dsimp only [uncurry]
  unfold kept_positions_loop.body
  by_cases lt : k < inputs.val.length
  swap
  · obtain rfl : k = inputs.val.length := by omega
    rw [LoopRounds.noItem inputs _ (List.drop_of_length_le (le_refl _))]
    simp only [bind_ok]
    refine Ends.ret ?_
    refine ⟨fun r eq => ?_,fun _ no => by cases no⟩
    cases eq
    exact ⟨places.size,fun j i at_ => by have := places.each j i at_; exact ⟨by omega,this.2⟩,places.ascending⟩
  obtain ⟨item,_,_⟩ := LoopRounds.item inputs k _ _ (List.drop_eq_getElem_cons lt)
  rw [item]
  simp only [bind_ok]
  have here : inputs.val[k]? = some inputs.val[k] := List.getElem?_eq_getElem lt
  generalize inputs.val[k] = input at here
  refine Ends.step (position_ends all next input upto) fun i ⟨lo,hi,before_,found⟩ => ?_
  split
  · rename_i eq
    refine Ends.ret ?_
    refine ⟨fun _ no => (by cases no),fun s => ?_⟩
    have eq : i.val = all.val.length := by simpa using congrArg UScalar.val eq
    have := (sub s).subset (show input ∈ inputs.val.drop k from List.mem_of_getElem? (i := 0) (by simpa using here))
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp this
    rw [List.getElem?_drop] at at_
    exact absurd at_ (before_ _ (by omega) (by have := (List.getElem?_eq_some_iff.mp at_).1; omega))
  · rename_i no
    have lt' : i.val < all.val.length := by
      have : i.val ≠ all.val.length := fun eq => no ((UScalar.eq_equiv _ _).mpr (by simpa using eq))
      omega
    have at_ := found lt'
    have := all.property
    have := inputs.property
    have := places.size
    obtain ⟨keep1,put,eq⟩ : ∃ w, alloc.vec.Vec.push keep i = ok w ∧ w.val = keep.val ++ [i] := by
      have := Straight.result (alloc.vec.Vec.push_spec keep i (by omega))
      simpa using this
    obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize i 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
    have sum : z.val = i.val + 1 := sum
    simp only [put,run,wraps,lift,bind_ok]
    refine Ends.ret ?_
    refine ⟨⟨k+1,rfl,lt,by dsimp only; omega,⟨by dsimp only; rw [eq,List.length_append]; simp; omega,?_,?_⟩,fun s => ?_⟩,by dsimp only; omega⟩
    · intro j m atj
      dsimp only at atj ⊢
      rw [eq] at atj
      by_cases old : j < keep.val.length
      · rw [List.getElem?_append_left old] at atj
        have := places.each j m atj
        exact ⟨by omega,this.2⟩
      · have : j = keep.val.length := by have := (List.getElem?_eq_some_iff.mp atj).1; simp at this; omega
        subst this
        rw [List.getElem?_concat_length] at atj
        cases atj
        exact ⟨by omega,by rw [at_,places.size,here],lt'⟩
    · intro j l m n less atj atl
      dsimp only at atj atl
      rw [eq] at atj atl
      have few := (List.getElem?_eq_some_iff.mp atl).1
      simp at few
      rw [List.getElem?_append_left (by omega)] at atj
      by_cases old : l < keep.val.length
      · rw [List.getElem?_append_left old] at atl
        exact places.ascending j l m n less atj atl
      · obtain rfl : l = keep.val.length := by omega
        rw [List.getElem?_concat_length] at atl
        cases atl
        have := (places.each j m atj).1
        omega
    · dsimp only
      have s := sub s
      rw [List.drop_eq_getElem_cons lt,show inputs.val[k] = input by rw [List.getElem?_eq_getElem lt] at here; simpa using here] at s
      have := after_first (i := i.val - next.val) s (fun j small at' => by
        rw [List.getElem?_drop] at at'
        exact before_ _ (by omega) (by omega) at') (by rw [List.getElem?_drop,show next.val + (i.val - next.val) = i.val by omega]; exact at_)
      rwa [List.drop_drop,show next.val + (i.val - next.val + 1) = z.val by omega] at this

theorem pick_sound {T : Type} (copy : core.marker.Copy T) (items : Slice T) (positions : Slice Std.Usize)
    (inside : ∀ i ∈ positions.val, i.val < items.val.length) :
    Ends (pick copy items positions) fun r => r.val.length = positions.val.length ∧
      ∀ (k : Nat) (i : Std.Usize), positions.val[k]? = some i → r.val[k]? = items.val[i.val]? := by
  unfold pick
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter positions = ok ⟨positions,0⟩ := rfl
  dsimp only
  rw [start,bind_ok]
  unfold pick_loop
  refine Ends.loops (fun x : core.slice.iter.Iter Std.Usize × alloc.vec.Vec T => ∃ k, x.1 = ⟨positions,k⟩ ∧ k ≤ positions.val.length ∧
    x.2.val.length = k ∧ ∀ (j : Nat) (i : Std.Usize), j < k → positions.val[j]? = some i → x.2.val[j]? = items.val[i.val]?)
    (fun x => positions.val.length - x.1.i) ?_ ⟨0,rfl,Nat.zero_le _,by simp [alloc.vec.Vec.with_capacity],fun j i lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨it,picked⟩ ⟨k,rfl,within,size,each⟩
  dsimp only at size each
  dsimp only [uncurry]
  unfold pick_loop.body
  by_cases lt : k < positions.val.length
  swap
  · obtain rfl : k = positions.val.length := by omega
    rw [LoopRounds.noItem positions _ (List.drop_of_length_le (le_refl _))]
    simp only [bind_ok]
    refine Ends.ret ?_
    exact ⟨size,fun j i at_ => each j i (List.getElem?_eq_some_iff.mp at_).1 at_⟩
  obtain ⟨item,_,mem⟩ := LoopRounds.item positions k _ _ (List.drop_eq_getElem_cons lt)
  rw [item]
  simp only [bind_ok]
  have here : positions.val[k]? = some positions.val[k] := List.getElem?_eq_getElem lt
  generalize positions.val[k] = i at here mem
  refine Ends.step (at_slice_ends items i (inside i mem)) fun x at_ => ?_
  have := positions.property
  obtain ⟨more,put,eq⟩ : ∃ w, alloc.vec.Vec.push picked x = ok w ∧ w.val = picked.val ++ [x] := by
    have := Straight.result (alloc.vec.Vec.push_spec picked x (by omega))
    simpa using this
  simp only [put,bind_ok]
  refine Ends.ret ?_
  refine ⟨⟨k+1,rfl,lt,by dsimp only; rw [eq,List.length_append]; simp; omega,fun j l less atj => ?_⟩,by dsimp only; omega⟩
  dsimp only
  rw [eq]
  rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
  · rw [List.getElem?_append_left (by omega)]
    exact each j l less atj
  · rw [here] at atj
    cases atj
    rw [← size,List.getElem?_concat_length,at_]

#print axioms kept_positions_exact
#print axioms pick_sound
end bald_layout_bin_merge_dedup
