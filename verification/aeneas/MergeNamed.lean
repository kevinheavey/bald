import MergeReal
import MergeReady

/-! One shard of `dedup_named`: it starts with empty tables, one for each name, and merges with one of the two merges. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- Whatever a map returns is what its function returned for some item. -/
theorem collected_all {I T U F : Type} {it : core.iter.traits.iterator.Iterator I T} {fn : core.ops.function.FnMut F T U} {f : F} {i : I} {xs : List T}
    (all : it.Yields i xs) (P : U → Prop) (each : ∀ x, Gives (fn.call_mut f x) fun r => P r.1 ∧ r.2 = f) :
    Gives (core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap it fn) (core.iter.traits.collect.FromIteratorVec U)
      ⟨i,f⟩) fun v => ∀ y ∈ v.val, P y := by
  have inner : ∀ acc, (∀ y ∈ acc, P y) → Gives (alloc.vec.FromIteratorVec.iterToList (core.iter.traits.iterator.IteratorMap it fn) ⟨i,f⟩ acc)
      fun out => ∀ y ∈ out, P y := by
    induction all with
    | nil stop =>
      intro acc old out ran
      rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at ran
      simp only [core.iter.adapters.map.Map.next,stop,bind_ok] at ran
      have := (show acc.reverse = out by simpa using ran)
      subst this
      simpa using old
    | @cons i j x xs step _ ih =>
      intro acc old
      rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
      simp only [core.iter.adapters.map.Map.next,step,bind_ok]
      refine Gives.step fun r next => ?_
      obtain ⟨⟨y,f1⟩,called,next⟩ := bound next
      obtain ⟨good,same⟩ := each x _ called
      have := (show (some y,_) = r by simpa using next)
      subst this
      dsimp only at same ⊢
      rw [same]
      exact ih _ (by simpa using ⟨good,old⟩)
  intro v ran
  simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at ran
  obtain ⟨l,all,ran⟩ := bound ran
  split at ran
  · have := (show _ = v by simpa using ran)
    subst this
    simpa using inner [] (by simp) _ all
  · simp at ran

/-- A new table is empty. -/
theorem new_table_empty (n : Std.Usize) (P : Slot → Prop) : Gives (Table.with_capacity n) fun t => Among P t.slots := by
  unfold Table.with_capacity
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun v made => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ?_
  exact empty_slots_among _ _ v made

/-- A shard keeps an end and an alignment for every name. -/
theorem merge_shard_names {M : Type} {n : Std.Usize} (inst : SectionMerge M) (sh : Std.Usize) (i : ShardInputs n) (ends aligns : Slice Std.U64) (m : M) :
    Gives (merge_shard inst sh i ends aligns m) fun r => r.1.val.length = ends.val.length ∧ r.2.1.val.length = aligns.val.length := by
  unfold merge_shard
  dsimp only
  unfold merge_shard_loop
  refine Gives.loops (fun x => x.2.1.val.length = ends.val.length ∧ x.2.2.1.val.length = aligns.val.length) ?_ ⟨rfl,rfl⟩
  rintro ⟨range,ends1,aligns1,m1⟩ ⟨one,two⟩
  dsimp only at one two
  unfold merge_shard_loop.body
  dsimp only [uncurry]
  refine Gives.step fun x next => ?_
  obtain ⟨o,range1⟩ := x
  cases o with
  | none => exact Gives.ret ⟨one,two⟩
  | some table =>
    refine Gives.step fun id id_ => Gives.step fun «section» section_ => Gives.step fun part part_ => ?_
    obtain ⟨own,long,offset⟩ := part
    refine Gives.step fun b b_ => ?_
    cases b with
    | true => exact Gives.ret ⟨one,two⟩
    | false =>
      refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun aligns2 set_ =>
        Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun r _ => ?_
      obtain ⟨top1,m2⟩ := r
      refine Gives.step fun ends2 put_ => Gives.ret ⟨?_,?_⟩
      · dsimp only; rw [(set_slice ends2 put_).2,List.length_set]; exact one
      · dsimp only; rw [(set_slice aligns2 set_).2,List.length_set]; exact two

theorem sound_of_whole {data : Nat → Slice Std.U8} {x : Share} {cost : Nat} (h : Whole data x cost) : Sound x cost := by
  obtain ⟨pow,_,size,cuts,cheap⟩ := h
  refine ⟨pow,size,fun f mf l ran => ?_,cheap⟩
  obtain ⟨l',ran',some_,most,_⟩ := cuts f mf
  obtain rfl := (show l = l' by simpa using ran.symm.trans ran')
  exact ⟨some_,most⟩

theorem read_vec {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

/-- One shard: which merge ran, and what it leaves. The words are those that it wrote. -/
theorem shard_sound {SHARDS OFFSETS : Std.Usize} (caps : alloc.vec.Vec Std.Usize) (long : Bool) (scanned) (estimate : Bool) (names) (total : Std.Usize) (tables)
    (scans : alloc.vec.Vec (ScanSec OFFSETS)) (ids) (nnames : Std.Usize) (many : Bool) (starts aligns data words) (hashed2 : Bool) (exact) (sh : Std.Usize) (cost : Nat → Nat)
    (ready : ∀ j x, Takes ⟨tables.deref,starts.deref,scans.deref,ids.deref,aligns.deref⟩ sh j x → Sound x (cost j)) (room : ((List.range tables.val.length).map cost).sum < 2^63)
    (near : ∀ j x, Takes ⟨tables.deref,starts.deref,scans.deref,ids.deref,aligns.deref⟩ sh j x → x.start ≤ Std.Usize.max) :
    Gives (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call SHARDS OFFSETS
      (caps,long,scanned,estimate,names,total,tables,scans,ids,nnames,many,starts,aligns,data,words,hashed2,exact) sh) fun d =>
        d.sizes.val.length = nnames.val ∧ d.aligns.val.length = nnames.val ∧
        (long = true → ∃ m, Upto ⟨tables.deref,starts.deref,scans.deref,ids.deref,aligns.deref⟩ sh (words.val.map fun w => w.1.val) (2^31+1) cost
          (fun x => Placed hashed2 (bytesIn data.deref x.section.val) x.long x.align.val) (HashedHolds data.deref words.deref hashed2) tables.val.length
          d.sizes.val d.aligns.val m) ∧
        (long = false → ∃ m, Upto ⟨tables.deref,starts.deref,scans.deref,ids.deref,aligns.deref⟩ sh (exact.val.map fun w => w.1.val) (2^32) cost
          (fun x => PlacedExact (bytesIn data.deref x.section.val) x.long x.align.val) (ExactHolds data.deref exact.deref) tables.val.length
          d.sizes.val d.aligns.val m) := by
  unfold dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call
  dsimp only
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
  refine Gives.step fun etables etables_ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun ltables ltables_ =>
    Gives.step fun sizes0 sizes_ => Gives.step fun aligns0 aligns_ => Gives.step fun writes writes_ => ?_
  have blank := collected_all (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) (fun t => t = []) (fun x => by
    show Gives (dedup_named.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared23UsizeHashTableDedupEntryGlobal.call_mut SHARDS OFFSETS long x) _
    unfold dedup_named.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared23UsizeHashTableDedupEntryGlobal.call_mut
    refine Gives.step fun _ _ => Gives.step fun t made => Gives.ret ⟨?_,rfl⟩
    simpa [hashbrown_1.table.HashTableTGlobal.with_capacity] using made.symm) etables etables_
  have blank' : ∀ t ∈ ltables.val, Among (Known []) t.slots := by
    revert ltables
    show Gives _ _
    split
    · split
      · refine Gives.step fun _ _ => collected_all (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) _ fun x => ?_
        exact Gives.step fun _ _ => Gives.step fun t made => Gives.ret ⟨new_table_empty _ _ t made,rfl⟩
      · split
        · refine collected_all (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) _ fun x => ?_
          exact Gives.step fun t made => Gives.ret ⟨new_table_empty _ _ t made,rfl⟩
        · exact Gives.ret (by simp [alloc.vec.Vec.new])
    · refine collected_all (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) _ fun x => ?_
      exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun t made => Gives.ret ⟨new_table_empty _ _ t made,rfl⟩
  have filled {x : Std.U64} {v : alloc.vec.Vec Std.U64} (made : alloc.vec.from_elem_global core.clone.CloneU64 x nnames = ok v) :
      v.val = List.replicate nnames.val x := by
    obtain ⟨v',made',is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 x nnames rfl)
    rw [made] at made'
    obtain rfl := (show v = v' by simpa using made')
    exact is
  have sizes_ := filled sizes_
  have aligns_ := filled aligns_
  have zero : ∀ top ∈ sizes0.val, top.val = 0 := by
    rw [sizes_]; intro top mem; rw [(List.mem_replicate.mp mem).2]; rfl
  have ones : ∀ a ∈ aligns0.val, a = 1#u64 := by
    rw [aligns_]; intro a mem; exact (List.mem_replicate.mp mem).2
  split
  · rename_i hashed
    simp only [lift,bind_ok]
    refine Gives.step fun r ran => ?_
    have kept := merge_shard_names _ _ _ _ _ _ r ran
    have up := merge_shard_sound (hashed_real data.deref words.deref hashed2) sh _ cost ready (by rw [read_vec]; exact room) near _ _ zero ones _
      (fun v => ⟨rfl,rfl,rfl,fun t at_ => blank' t (List.mem_of_getElem? at_)⟩) r ran
    obtain ⟨s,a,m⟩ := r
    refine Gives.ret ⟨?_,?_,fun _ => ⟨m,?_⟩,fun no => ?_⟩
    · exact kept.1.trans ((congrArg List.length sizes_).trans (List.length_replicate ..))
    · exact kept.2.trans ((congrArg List.length aligns_).trans (List.length_replicate ..))
    · simp only [read_vec] at up; exact up
    · rw [hashed] at no; cases no
  · rename_i hashed
    simp only [lift,bind_ok]
    refine Gives.step fun r ran => ?_
    have kept := merge_shard_names _ _ _ _ _ _ r ran
    have up := merge_shard_sound (exact_real data.deref exact.deref) sh _ cost ready (by rw [read_vec]; exact room) near _ _ zero ones _
      (fun v => ⟨rfl,rfl,fun t at_ b o has => by
        rw [blank t (List.mem_of_getElem? at_)] at has
        obtain ⟨e,none_,_⟩ := has
        cases none_⟩) r ran
    obtain ⟨s,a,m⟩ := r
    refine Gives.ret ⟨?_,?_,fun yes => absurd yes hashed,fun _ => ⟨m,?_⟩⟩
    · exact kept.1.trans ((congrArg List.length sizes_).trans (List.length_replicate ..))
    · exact kept.2.trans ((congrArg List.length aligns_).trans (List.length_replicate ..))
    · simp only [read_vec] at up; exact up

#print axioms shard_sound
#print axioms collected_all
#print axioms new_table_empty
#print axioms merge_shard_names
#print axioms sound_of_whole
end bald_layout_bin_merge_dedup
