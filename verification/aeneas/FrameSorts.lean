import FrameStored
import SortedItems

/-! The rows of `.eh_frame_hdr` are sorted by `sort_by_position`, which is proved. -/
open Aeneas Aeneas.Std Result bald_output_apply_eh
namespace FrameSorts
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]

/-- The function that `write_eh_frame` calls is the one that [SortedItems](SortedItems.lean) is about, on a machine with some number of threads. -/
structure Called (β : Type) [_root_.bald_bucket_sort.Foreign β] (par : bald_par.Par) : Prop where
  same : ∀ rows : alloc.vec.Vec (Std.U64 × Std.U64), bald_output_apply_eh.bald_bucket_sort.sort_by_position (σ := σ) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64)
      (BuiltinCopy (Std.U64 × Std.U64)) write_eh_frame.closure_5.Insts.CoreOpsFunctionFnTupleShared6PairU64U64U64 par rows () =
    _root_.bald_bucket_sort.sort_by_position (σ := β) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64)
      (BuiltinCopy (Std.U64 × Std.U64)) write_eh_frame.closure_5.Insts.CoreOpsFunctionFnTupleShared6PairU64U64U64 par rows ()
  wide : System.Platform.numBits = 64
  threads : ∃ n : Std.Usize, _root_.bald_bucket_sort.rayon_core.current_num_threads (σ := β) = ok n ∧ 0 < n.val ∧ n.val * 4 ≤ Std.Usize.max

/-- **The table of the index is sorted by address**, for up to 2^32 rows. -/
theorem sorts {β : Type} [_root_.bald_bucket_sort.Foreign β] {par : bald_par.Par} (called : Called (σ := σ) β par) : FrameStored.Sorts (σ := σ) par where
  sort rows few := by
    obtain ⟨n,runs,alive,sane⟩ := called.threads
    obtain ⟨out,run,perm,order⟩ := SortedItems.rows_sorted (σ := β) called.wide (ord := Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64)
      ⟨fun _ _ => rfl,fun _ _ => rfl,PairSort.pair_lt_default⟩ (fn := write_eh_frame.closure_5.Insts.CoreOpsFunctionFnTupleShared6PairU64U64U64) (f := ())
      (fun _ => rfl) (BuiltinCopy (Std.U64 × Std.U64)) par rows few runs alive sane
    exact ⟨out,(called.same rows).trans run,perm,order.imp fun h => by omega⟩

#print axioms sorts
end FrameSorts
