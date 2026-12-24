import LayoutBinOrder
import IteratorStream
import LoopRounds

/-! After a sort, each input gets its new offset, and the others keep theirs. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
namespace StoredOffsets

abbrev Id := bald_input_types.InputSectionId

/-- What the one write of `Rows` has to do. `offset` reads the offset of an input that has a row. -/
def Writes {R : Type} (inst : Rows R) (offset : R → Id → Option Std.U64) : Prop :=
  ∀ rows (i : Id) x, offset rows i ≠ none → ∃ new, inst.set_offset rows i x = ok new ∧ offset new i = some x ∧
    ∀ j, j ≠ i → offset new j = offset rows j

variable {R I : Type} {inst : Rows R} {next : core.iter.traits.iterator.Iterator I (Id × Std.U64)} {offset : R → Id → Option Std.U64}

/-- **Each input gets the offset that the iterator pairs it with**, and no other row changes. -/
theorem store_exact (writes : Writes inst offset) {it : I} {pairs : List (Id × Std.U64)} (reads : IteratorStream.Reads next.next it pairs) :
    ∀ rows, (pairs.map Prod.fst).Nodup → (∀ e ∈ pairs, offset rows e.1 ≠ none) → ∃ new, store inst next rows it = ok new ∧
      (∀ e ∈ pairs, offset new e.1 = some e.2) ∧ ∀ x, x ∉ pairs.map Prod.fst → offset new x = offset rows x := by
  unfold store
  induction reads with
  | nil stop =>
    intro rows _ _
    refine ⟨rows,?_,(fun _ h => by cases h),fun _ _ => rfl⟩
    unfold store_loop
    refine LoopRounds.last ?_
    simp only [store_loop.body,stop,bind_ok,uncurry]
  | @cons it later e pairs step _ ih =>
    intro rows distinct known
    obtain ⟨away,distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨mid,run,put,keep⟩ := writes rows e.1 e.2 (known e List.mem_cons_self)
    obtain ⟨new,rest,each,others⟩ := ih mid distinct fun x mx => by
      rw [keep x.1 fun h => away (h ▸ List.mem_map_of_mem mx)]
      exact known x (List.mem_cons_of_mem _ mx)
    refine ⟨new,?_,fun x mx => ?_,fun x mx => ?_⟩
    · unfold store_loop at rest ⊢
      refine (LoopRounds.more ?_).trans rest
      simp only [store_loop.body,step,run,bind_ok,uncurry]
    · rcases List.mem_cons.mp mx with rfl | mx
      · rw [others _ away,put]
      · exact each x mx
    · rw [List.map_cons,List.mem_cons,not_or] at mx
      rw [others x mx.2,keep x mx.1]

#print axioms store_exact
end StoredOffsets
