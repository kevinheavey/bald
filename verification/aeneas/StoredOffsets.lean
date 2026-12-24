import LayoutBinOrder
import LoopRounds

/-! After a sort, each input gets the offset that `assign` gave it, and the others keep theirs. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
namespace StoredOffsets

abbrev Id := bald_input_types.InputSectionId

/-- What the one write of `Rows` has to do. `offset` reads the offset of an input that has a row. -/
def Writes {R : Type} (inst : Rows R) (offset : R → Id → Option Std.U64) : Prop :=
  ∀ rows (i : Id) x, offset rows i ≠ none → ∃ new, inst.set_offset rows i x = ok new ∧ offset new i = some x ∧
    ∀ j, j ≠ i → offset new j = offset rows j

private theorem next_some {α : Type} (s : Slice α) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  simp [h]; rfl

private theorem next_none {α : Type} (s : Slice α) (i : Nat) (h : ¬i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  simp [h]

theorem walk {R : Type} {inst : Rows R} {offset : R → Id → Option Std.U64} (writes : Writes inst offset) (inputs : Slice Id)
    (places : Slice (Std.U64 × Std.U64)) (same : places.val.length = inputs.val.length) (distinct : inputs.val.Nodup) (n : Nat) :
    ∀ (i : Nat) (rows : R), i + n = inputs.val.length → (∀ x ∈ inputs.val, offset rows x ≠ none) →
      ∃ new, store_loop inst ⟨⟨inputs,i⟩,⟨places,i⟩⟩ rows = ok new ∧
        (∀ k (lt : k < inputs.val.length), i ≤ k → offset new inputs.val[k] = some (places.val[k]'(same.symm ▸ lt)).1) ∧
        ∀ x, x ∉ inputs.val.drop i → offset new x = offset rows x := by
  induction n with
  | zero =>
    intro i rows all known
    refine ⟨rows,?_,fun k lt le => by omega,fun _ _ => rfl⟩
    unfold store_loop
    refine LoopRounds.last ?_
    simp only [store_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,next_none inputs i (by omega),bind_ok,uncurry]
  | succ n ih =>
    intro i rows all known
    have lt : i < inputs.val.length := by omega
    have lt' : i < places.val.length := by omega
    obtain ⟨mid,run,put,keep⟩ := writes rows inputs.val[i] places.val[i].1 (known _ (List.getElem_mem lt))
    obtain ⟨new,rest,done_,others⟩ := ih (i+1) mid (by omega) fun x mx => by
      by_cases e : x = inputs.val[i]
      · rw [e,put]; simp
      · rw [keep x e]; exact known x mx
    have later : inputs.val[i] ∉ inputs.val.drop (i+1) := by
      have := distinct.sublist (List.drop_sublist i _)
      rw [List.drop_eq_getElem_cons lt] at this
      exact (List.nodup_cons.mp this).1
    refine ⟨new,?_,fun k ltk le => ?_,fun x mx => ?_⟩
    · unfold store_loop at rest ⊢
      refine (LoopRounds.more ?_).trans rest
      simp only [store_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,next_some inputs i lt,
        next_some places i lt',bind_ok,uncurry,run]
    · rcases Nat.eq_or_lt_of_le le with rfl | more
      · rw [others _ later,put]
      · exact done_ k ltk more
    · rw [List.drop_eq_getElem_cons lt,List.mem_cons,not_or] at mx
      rw [others x mx.2,keep x mx.1]

/-- **Each input gets its own offset**, and no other row changes. -/
theorem store_exact {R : Type} {inst : Rows R} {offset : R → Id → Option Std.U64} (writes : Writes inst offset) (rows : R) (inputs : Slice Id)
    (places : Slice (Std.U64 × Std.U64)) (same : places.val.length = inputs.val.length) (distinct : inputs.val.Nodup)
    (known : ∀ x ∈ inputs.val, offset rows x ≠ none) : ∃ new, store inst rows inputs places = ok new ∧
      (∀ k (lt : k < inputs.val.length), offset new inputs.val[k] = some (places.val[k]'(same.symm ▸ lt)).1) ∧
      ∀ x, x ∉ inputs.val → offset new x = offset rows x := by
  obtain ⟨new,run,each,others⟩ := walk writes inputs places same distinct inputs.val.length 0 rows (by omega) known
  refine ⟨new,?_,fun k lt => each k lt (Nat.zero_le k),fun x mx => others x (by simpa using mx)⟩
  unfold store
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact run

#print axioms store_exact
end StoredOffsets
