import DriverProductionSlotsMerge
import DriverSlotsDispatch

/-! The same scan slice drives both the normal MIR decision and the translated
serial loop. In particular, deferred addresses can bypass the length sum
without imposing any eager-file condition on the loop. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases
open bald_layout_ifunc_aliases.bald_got_types GotTables
namespace LinkReference.Equivalence.DriverGotFallback
open DriverProductionSlots

variable {τ : Type} [Foreign τ] [ForeignCalls τ]
    {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool)
    (imported : T) (files : Slice (bald_input_types.ObjectFile (σ := τ)))
    (res : bald_resolve_types.Resolution (σ := τ)) (flags : Slice Std.U8)
    (iplt : bald_iplt_table.IpltTable)

/-- Empty requests skip even the deferred-address test inside the callee.
Every field of the incoming table survives. -/
theorem unchanged (scans : Slice Scan) (empty : ∀ s ∈ scans.val, s.got.val = [])
    (policy : bald_elf_types.Arch × Bool × Bool × Bool × Bool) (t : GotTable) :
    got.merge_files inst t scans (files,res,flags,iplt) policy imported = ok (.Ok (),t) := by
  have rounds : ∀ (todo : List Scan) (i : Nat), scans.val.drop i = todo →
      files_ inst files res flags iplt policy imported ⟨scans,i⟩ t = ok (.Ok (),t) := by
    intro todo
    induction todo with
    | nil =>
      intro i rest
      exact LoopRounds.last (by
        simp only [got.merge_files_loop.body,LoopRounds.noItem scans i rest,bind_ok,uncurry])
    | cons s todo ih =>
      intro i rest
      obtain ⟨next,tail,mem⟩ := LoopRounds.item scans i s todo rest
      refine (LoopRounds.more ?_).trans (ih (i+1) tail)
      simp only [got.merge_files_loop.body,next,bind_ok,uncurry]
      refine (Straight.pass (x := true) (by simp [alloc.vec.Vec.is_empty,empty s mem]) _).trans rfl
  unfold got.merge_files
  exact (Straight.pass (r := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter scans)
    rfl _).trans (rounds scans.val 0 rfl)

/-- No serial or canonical bit is supplied by the caller of this projection.
The latter comes from the same dispatch that selects the serial branch. -/
def run (checked parallel gnu direct lld pic hasIfuncs : Bool) (scans : Slice Scan)
    (t : GotTable) :=
  match DriverSlotsDispatch.dispatch checked (fun s : Scan => s.got.val)
      (·.deferred_global_addresses) scans.val parallel gnu direct lld with
  | some (true,canonical) => some (got.merge_files inst t scans (files,res,flags,iplt)
      (.X86_64,lld,pic,canonical,hasIfuncs) imported)
  | _ => none

theorem serial (checked parallel gnu direct lld pic hasIfuncs : Bool) (scans : Slice Scan)
    (empty : ∀ s ∈ scans.val, s.got.val = []) (t : GotTable) :
    run inst imported files res flags iplt checked parallel gnu direct lld pic hasIfuncs scans t =
      some (ok (.Ok (),t)) := by
  unfold run
  rw [DriverSlotsDispatch.fallback checked (fun s : Scan => s.got.val) _ _ empty]
  exact congrArg some (unchanged inst imported files res flags iplt scans empty _ t)

#print axioms unchanged
#print axioms serial
end LinkReference.Equivalence.DriverGotFallback
