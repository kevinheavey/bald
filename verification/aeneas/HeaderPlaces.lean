import ElfReplaceHeaders
import YieldLoop

/-! The section headers of what a patch moved say the new places. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_headers
open PartialLoop (Gives)
namespace HeaderPlaces

abbrev Sec := bald_elf_replace_elf.Section
abbrev Place := Std.Usize × Std.U64 × Std.U64 × Std.U64

/-- The section `s` with number `i`, after `places`: the last one for it holds, if there is any. -/
def told (places : List Place) (i : Nat) (s : Sec) : Sec :=
  match places.reverse.find? fun p => p.1.val == i with
  | some (_,address,offset,size) => { s with addr := address, offset := offset, size := size }
  | none => s

theorem index_mut_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_mut_usize v i) fun r =>
    v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y := by
  unfold Slice.index_mut_usize
  refine Gives.step fun x ran => Gives.ret ⟨?_,fun y => by simp⟩
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

/-- **The headers after a patch.** Each section has its new address, file offset and size if the patch moved it. Nothing else of it
changes, and no other section does. -/
theorem settle_exact (sections : Slice Sec) (places : Slice Place) : Gives (settle sections places) fun after =>
    ∀ i : Nat, after.val[i]? = sections.val[i]?.map (told places.val i) := by
  unfold settle
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨places,0⟩ : core.slice.iter.Iter Place) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  unfold settle_loop
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofSlice places 0) (fun i (now : Slice Sec) => (i,now))
    (fun before now => ∀ i : Nat, now.val[i]? = sections.val[i]?.map (told before i)) ?_ ?_ (fun i => by rw [show told [] i = id from rfl]; simp)
  · rintro i j ⟨n,address,offset,size⟩ now before next _ all_
    unfold settle_loop.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    refine Gives.step fun ⟨s,back⟩ at_ => Gives.ret ⟨_,rfl,fun i => ?_⟩
    obtain ⟨here,set⟩ := index_mut_slice _ at_
    dsimp only at here set
    rw [set]
    have was := all_ i
    by_cases same : n.val = i
    · subst same
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
      rw [List.getElem?_set_self lt]
      rw [here] at was
      cases old : sections.val[n.val]? with
      | none => rw [old] at was; cases was
      | some o =>
        rw [old] at was
        obtain rfl := Option.some.inj was
        simp only [Option.map_some,told,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
          List.find?_cons,beq_self_eq_true]
        split <;> rfl
    · rw [List.getElem?_set_ne same,was]
      congr 1
      funext o
      simp [told,same]
  · rintro i j now next all_
    unfold settle_loop.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    exact Gives.ret (by simpa using all_)

#print axioms settle_exact
end HeaderPlaces
