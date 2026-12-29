import DriverProductionSlotsMerge
import IfuncShares

/-! The reservation guard uses the longest request slice returned by
stubs::gather. Its result is independent of the origins cache here. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases
namespace LinkReference.Equivalence.DriverGotFallback
open DriverProductionSlots

def vacant := Array.to_slice (Std.Array.empty bald_got_key.GotEntry)

private theorem returned {α : Type} {r : Result α} {v : α}
    (h : ∃ b, r = ok b ∧ b = v) : r = ok v := by
  obtain ⟨_,run,rfl⟩ := h
  exact run

variable {τ : Type} [Foreign τ]

/-- No requests or stub targets. Other fields, including deferred flags,
may vary from file to file. -/
theorem gather (o : origins.Origins (σ := τ))
    (files : Slice (bald_input_types.ObjectFile (σ := τ))) (how : stubs.Uses)
    (flags : Slice Std.U8) (scans : Slice Scan)
    (empty : ∀ s ∈ scans.val, s.got.val = [] ∧ s.canonical_ifuncs = none ∧
      s.ifunc_targets.val = []) :
    stubs.gather scans (files,o) how flags noStubs ⟨[]⟩ =
      ok (some (vacant,false),flags,noStubs,⟨[]⟩) := by
  unfold stubs.gather
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    lift,bind_ok,uncurry,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    stubs.gather_loop0]
  apply returned
  refine IfuncSlots.each _ scans (fun _ a => a = (flags,noStubs,⟨[]⟩,⟨[]⟩,vacant,false)) _ ?_ ?_ rfl
  · rintro n s rest _ dr rfl
    obtain ⟨next,_,mem⟩ := LoopRounds.item scans n s rest dr
    obtain ⟨got,canonical,targets⟩ := empty s mem
    refine ⟨_,?_,rfl⟩
    simp only [stubs.gather_loop0.body,next,bind_ok,uncurry]
    have longest : ¬ alloc.vec.Vec.len s.got > Slice.len vacant := by
      change ¬ (Slice.len vacant).val < (alloc.vec.Vec.len s.got).val
      simp [got]
    simp [longest,canonical,alloc.vec.Vec.is_empty,targets]
  · rintro n _ dr rfl
    exact ⟨_,by simp only [stubs.gather_loop0.body,LoopRounds.noItem scans n dr,bind_ok,uncurry],rfl⟩

open AllPaths

/-- Even when there are IFUNC targets, successful gathering cannot
select a reservation sample from files with no GOT requests. -/
theorem longest (o : origins.Origins (σ := τ))
    (files : Slice (bald_input_types.ObjectFile (σ := τ))) (how : stubs.Uses)
    (flags : Slice Std.U8) (scans : Slice Scan) (empty : ∀ s ∈ scans.val, s.got.val = []) :
    Every (stubs.gather scans (files,o) how flags noStubs ⟨[]⟩)
      fun r => r.1 = none ∨ r.1 = some (vacant,false) := by
  have rounds : ∀ (todo : List Scan) (i : Nat), scans.val.drop i = todo →
      ∀ f t d places, Every (stubs.gather_loop0 o ⟨scans,i⟩ how f t d files o.known places vacant false)
        fun r => r.1 = none ∨ r.1 = some (vacant,false) := by
    intro todo
    induction todo with
    | nil =>
      intro i rest f t d places
      unfold stubs.gather_loop0
      refine GotTables.looped ?_
      simp only [stubs.gather_loop0.body,LoopRounds.noItem scans i rest,bind_ok,uncurry]
      exact Every.value (.inr rfl)
    | cons s todo ih =>
      intro i rest f t d places
      obtain ⟨next,tail,mem⟩ := LoopRounds.item scans i s todo rest
      have small : ¬ alloc.vec.Vec.len s.got > Slice.len vacant := by
        change ¬ (Slice.len vacant).val < (alloc.vec.Vec.len s.got).val
        simp [empty s mem]
      unfold stubs.gather_loop0
      refine GotTables.looped ?_
      simp only [stubs.gather_loop0.body,next,bind_ok,uncurry,small,ite_false]
      cases s.canonical_ifuncs
      all_goals
        repeat' first
          | exact Every.value (ih (i+1) tail _ _ _ _)
          | exact Every.value (.inl rfl)
          | refine Every.step fun _ _ => ?_
          | refine Every.either (fun _ => ?_) (fun _ => ?_)
  unfold stubs.gather
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    lift,bind_ok,uncurry,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact rounds scans.val 0 rfl _ _ _ _

#print axioms longest
#print axioms gather
end LinkReference.Equivalence.DriverGotFallback
