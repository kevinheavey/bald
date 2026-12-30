import SentinelFill
import TrapCases

/-! `pointers` for the list of constructors in [the cases](TrapCases.lean): the bytes between its two pointers and those after the section stay. -/
open Aeneas Aeneas.Std Result bald_pe_write_image TrapCases
open LinkBytes (bytes)
namespace SentinelExample

#guard ends == some ([1,1] ++ List.replicate 8 255 ++ List.replicate 6 1 ++ List.replicate 8 0 ++ List.replicate 8 1)

private theorem between_all {r out} (run : ended = ok (r,out)) : ∀ i, i < 32 → i < 2 ∨ 10 ≤ i ∧ i < 16 ∨ 24 ≤ i → (bytes out.val).data[i]? = some 1 := by
  intro i lt free
  obtain ⟨edits,edited,all⟩ := SentinelFill.pointers run
  refine (edited.others i fun e mem => ?_).trans ?_
  · obtain ⟨list,own,s,hs,wide,at_⟩ := all e mem
    have own : some (⟨0#u32,2#u64⟩ : SentinelFill.List_) = some list ∨ none = some list := own
    simp only [reduceCtorEq,or_false,Option.some.injEq] at own
    subst own
    obtain rfl : part 64#u32 24#u64 0#u64 = s := Option.some.inj hs
    have wide : e.2 = 8 := wide
    rcases at_ with at_ | ⟨n,used,at_⟩
    · have at_ : e.1 = 2 := at_
      omega
    · have n24 : n = 24 := by
        rcases used with ⟨r,no,_⟩ | ⟨k,size,rfl⟩
        · cases no
        · unfold bald_pe_write_prepare.Prepared.original_size at size
          obtain ⟨j,hj,size⟩ := PartialLoop.bound size
          obtain ⟨o,ho,size⟩ := PartialLoop.bound size
          obtain ⟨o',hc,size⟩ := PartialLoop.bound size
          obtain ⟨s',hs',size⟩ := PartialLoop.bound size
          obtain rfl : none = o := by have := SentinelFill.got ho; rw [this]; simp [listed,alloc.vec.Vec.deref]
          obtain rfl : none = o' := YieldLoop.same_value hc
          have hs' := PartialLoop.got s' hs'
          rw [TrapFill.index_is hj] at hs'
          obtain rfl : part 64#u32 24#u64 0#u64 = s' := Option.some.inj hs'
          rw [← YieldLoop.same_value size]; rfl
      subst n24
      have at_ : e.1+e.2 = 24 := at_
      omega
  · clear free
    revert i
    decide +kernel

theorem between {r out} (run : ended = ok (r,out)) : [0,1,10,11,12,13,14,15,24,25,30,31].map (fun i => (bytes out.val).data[i]?) = [0,1,10,11,12,13,14,15,24,25,30,31].map fun _ => some 1 :=
  List.map_congr_left fun i mem => between_all run i (by revert i; decide) (by revert i; decide)

#print axioms between
end SentinelExample
