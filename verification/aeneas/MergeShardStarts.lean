import MergeRealEnds
import MergeNamed

/-! What a shard of `dedup_named` does before its merge returns: it makes a table for each name, with room for all fragments. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

open Aeneas.Std.core.iter.traits.iterator (Iterator IteratorMap IteratorSliceIter) in
theorem maps_yield {I T U F : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) (fn : core.ops.function.FnMut F T U) (f : F) {P : U → Prop}
    (call : ∀ x ∈ xs, ∃ y, fn.call_mut f x = ok (y,f) ∧ P y) : ∃ ys, (IteratorMap it fn).Yields ⟨i,f⟩ ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, P y := by
  induction h with
  | @nil s t stop => exact ⟨[],.nil (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,stop]),rfl,by simp⟩
  | @cons s t x xs step _ ih =>
    obtain ⟨ys,run,size,all⟩ := ih fun y mem => call y (List.mem_cons_of_mem _ mem)
    obtain ⟨y,made,good⟩ := call x (by simp)
    refine ⟨y :: ys,.cons (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,step,made]) run,by simp [size],?_⟩
    rintro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact good
    · exact all z mem

/-- A slice is mapped and collected if the closure returns for each element. -/
theorem slice_collects {T U F : Type} (s : Slice T) (fn : core.ops.function.FnMut F T U) (f : F) {P : U → Prop} (call : ∀ x ∈ s.val, ∃ y, fn.call_mut f x = ok (y,f) ∧ P y) :
    Ends (core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter T) fn)
      (core.iter.traits.collect.FromIteratorVec U) ⟨⟨s,0⟩,f⟩) fun v => v.val.length = s.val.length ∧ ∀ y ∈ v.val, P y := by
  obtain ⟨ys,run,size,all⟩ := maps_yield (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice s 0) fn f (P := P) (by simpa using call)
  rw [List.drop_zero] at size
  obtain ⟨v,made,is⟩ := run.collect (by rw [size]; exact s.property)
  exact ⟨v,made,by rw [is]; exact size,by rw [is]; exact all⟩

/-- `any` and `find` over a slice return if the test does. -/
theorem slice_finds {T F : Type} (s : Slice T) (fn : core.ops.function.FnMut F T Bool) (f : F) (call : ∀ x ∈ s.val, ∃ b, fn.call_mut f x = ok (b,f)) :
    Ends (core.slice.iter.IteratorSliceIter.find fn ⟨s,0⟩ f) fun r => ∀ x, r.1 = some x → x ∈ s.val := by
  classical
  have yields := Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice s 0
  rw [List.drop_zero] at yields
  obtain ⟨j,run,_⟩ := yields.find fn f (fun x => if h : x ∈ s.val then (call x h).choose else false) (fun x mem => by
    rw [dite_eq_left mem]; exact (call x mem).choose_spec)
  exact ⟨_,run,fun x is => List.mem_of_find?_eq_some is⟩

theorem slice_any {T F : Type} (s : Slice T) (fn : core.ops.function.FnMut F T Bool) (f : F) (call : ∀ x ∈ s.val, ∃ b, fn.call_mut f x = ok (b,f)) :
    Returns (core.slice.iter.IteratorSliceIter.any fn ⟨s,0⟩ f) := by
  obtain ⟨r,run,_⟩ := slice_finds s fn f call
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default
  unfold core.slice.iter.IteratorSliceIter.find at run
  rw [run]
  exact ⟨_,bind_tc_ok _ _⟩

theorem sketch_ends (own : Slice FragScan) (sketch : bald_cardinality.Cardinality) : Ends (shard_estimates_loop0_loop0 ⟨own,0⟩ sketch) fun _ => True := by
  unfold shard_estimates_loop0_loop0
  refine Ends.loops (fun x : core.slice.iter.Iter FragScan × bald_cardinality.Cardinality => x.1.slice = own) (fun x => x.1.slice.val.length - x.1.i) ?_ rfl
  rintro ⟨⟨s,k⟩,sketch⟩ rfl
  dsimp only [uncurry]
  unfold shard_estimates_loop0_loop0.body
  by_cases lt : k < s.val.length
  · rw [element_at s k (List.getElem?_eq_getElem lt)]
    simp only [bind_ok,uncurry,bald_cardinality.Cardinality.insert]
    exact Ends.ret ⟨rfl,by dsimp only; omega⟩
  · rw [element_end s k (by omega)]
    simp only [bind_ok,uncurry]
    exact Ends.ret trivial

/-- The sketches of a shard, one for each name. -/
theorem sketches_end {n : Std.Usize} (tables : Slice MergeInputId) (scans : Slice (ScanSec n)) (names : Slice MergeNameId) (count sh : Std.Usize)
    (named : ∀ id ∈ tables.val, ∃ ni, names.val[place id]? = some ni ∧ ni.val < count.val)
    (parts : ∀ id ∈ tables.val, ∀ sec : Std.Usize, sec.val = place id → Returns (shard_part scans sec sh)) :
    Ends (shard_estimates tables scans names count sh) fun v => v.val.length = count.val := by
  unfold shard_estimates
  simp only [bald_cardinality.Cardinality.Insts.CoreDefaultDefault.default,bind_ok]
  obtain ⟨v,made,is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec bald_cardinality.Cardinality.Insts.CoreCloneClone () count rfl)
  refine Ends.take made ?_
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  unfold shard_estimates_loop0
  refine Ends.loops (fun x : core.slice.iter.Iter MergeInputId × alloc.vec.Vec bald_cardinality.Cardinality => x.1.slice = tables ∧ x.2.val.length = count.val)
    (fun x => x.1.slice.val.length - x.1.i) ?_ ⟨rfl,by rw [is]; simp⟩
  rintro ⟨⟨s,k⟩,v⟩ ⟨rfl,size⟩
  dsimp only at size
  dsimp only [uncurry]
  unfold shard_estimates_loop0.body
  by_cases lt : k < s.val.length
  · rw [element_at s k (List.getElem?_eq_getElem lt)]
    simp only [bind_ok,uncurry]
    have mem := List.getElem_mem lt
    generalize s.val[k] = id at mem
    obtain ⟨ni,at_,small⟩ := named id mem
    refine Ends.step (index_place id) fun sec sec_ => ?_
    refine Ends.take (slice_at (by rw [sec_]; exact at_)) ?_
    refine Ends.take (x := UScalar.cast .Usize ni) rfl ?_
    have slot := small_size ni
    obtain ⟨sketch,back,taken,_,put⟩ := mut_at (v := v) (i := UScalar.cast .Usize ni) (by rw [slot,size]; exact small)
    refine Ends.take taken ?_
    obtain ⟨⟨own,longs,off⟩,part⟩ := parts id mem sec sec_
    refine Ends.take part ?_
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine Ends.step (sketch_ends own sketch) fun sketch1 _ => Ends.ret ⟨⟨rfl,?_⟩,by dsimp only; omega⟩
    dsimp only
    rw [put,List.length_set]
    exact size
  · rw [element_end s k (by omega)]
    simp only [bind_ok,uncurry]
    exact Ends.ret size

theorem writable {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.deref_mut v = (v.deref,fun s => ⟨s⟩) := by
  unfold alloc.vec.Vec.deref_mut
  congr 1
  apply Slice.ext
  rw [read_vec]
  rfl

/-- The capacity model starts from zero. Sampling preserves this hint, including
the saturation and the upper bound on the initial reservation. -/
theorem sampled_hint (c : bald_cardinality.Cardinality) (total : Std.Usize) :
    sketch.sampled_capacity c total = ok 0#usize := by
  obtain ⟨limit,div,_⟩ := Straight.result (Std.Usize.div_spec total (y := 32#usize) (by decide))
  simp only [sketch.sampled_capacity, bald_cardinality.Cardinality.capacity,
    LARGE_MERGE_SHARDS, lift, bind_ok, div]
  have shift : 1#usize <<< sketch.SAMPLE_SHIFT = ok (⟨(1#usize : Std.Usize).bv.shiftLeft 6⟩ : Std.Usize) := by
    have wide : 6 < UScalarTy.numBits .Usize := by have := System.Platform.numBits_eq; simp; omega
    unfold sketch.SAMPLE_SHIFT
    change UScalar.shiftLeft 1#usize 6 = _
    rw [UScalar.shiftLeft,ite_eq_left wide]
  have zero (n : Std.Usize) : Usize.saturating_mul 0#usize n = 0#usize := by
    apply UScalar.eq_of_val_eq
    show (UScalar.saturating_mul 0#usize n).val = 0
    rw [UScalar.saturating_mul_val_eq]
    simp
  first | rw [shift, bind_ok, zero] | rw [zero]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have lower : (0#usize).val = 0 := rfl
  unfold core.cmp.impls.OrdUsize.min
  split
  · rename_i h
    rw [UScalar.lt_equiv] at h
    omega
  · rfl

/-- Everything before the merge returns, whatever the result words are, so the merge can be run on the words that it needs. -/
theorem shard_starts {SHARDS OFFSETS : Std.Usize} (caps : alloc.vec.Vec Std.Usize) (scanned) (estimate : Bool) (names) (total : Std.Usize) (tables)
    (scans : alloc.vec.Vec (ScanSec OFFSETS)) (ids) (nnames : Std.Usize) (many : Bool) (starts aligns data) (hashed2 : Bool) (sh : Std.Usize)
    {fragments bytes most : Nat} (all : Bounded fragments bytes most) (small : ∀ c ∈ caps.val, 2 * c.val ≤ fragments ∨ c.val < 2^28)
    (one : caps.val.length = nnames.val) (two : names.val.length = nnames.val) (known : ∀ es, scanned = some es → ∀ e ∈ es.val, sh.val < e.2.val.length)
    (sketches : Ends (shard_estimates tables.deref scans.deref ids.deref nnames sh) fun v => v.val.length = nnames.val) :
    ∃ (ends als : Slice Std.U64), ends.val = List.replicate nnames.val 0#u64 ∧ als.val = List.replicate nnames.val 1#u64 ∧
      (∃ m : HashedMerge, m.tables.val.length = nnames.val ∧ (∀ t ∈ m.tables.val, Open t fragments) ∧ (∀ v, m.writes = some v → v.val.length = nnames.val) ∧
        ∀ words exact, Returns (merge_shard HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge sh ⟨tables.deref,starts.deref,scans.deref,ids.deref,aligns.deref⟩ ends als
            { m with data := data.deref, results := words.deref, hashed2 := hashed2 }) →
          Returns (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call SHARDS OFFSETS
            (caps,true,scanned,estimate,names,total,tables,scans,ids,nnames,many,starts,aligns,data,words,hashed2,exact) sh)) ∧
      (∃ m : ExactMerge, m.tables.val.length = nnames.val ∧ (∀ v, m.writes = some v → v.val.length = nnames.val) ∧
        ∀ words exact, Returns (merge_shard ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge sh ⟨tables.deref,starts.deref,scans.deref,ids.deref,aligns.deref⟩ ends als
            { m with data := data.deref, results := exact.deref }) →
          Returns (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call SHARDS OFFSETS
            (caps,false,scanned,false,names,total,tables,scans,ids,nnames,many,starts,aligns,data,words,hashed2,exact) sh)) := by
  obtain ⟨sizes,sizes_,sizes_is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 nnames rfl)
  obtain ⟨ones,ones_,ones_is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 1#u64 nnames rfl)
  -- One table for each name.
  have blank (long : Bool) := slice_collects caps.deref (dedup_named.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared23UsizeHashTableDedupEntryGlobal SHARDS OFFSETS) long
    (P := fun _ => True) (fun x _ => by
      refine ⟨[],?_,trivial⟩
      show dedup_named.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared23UsizeHashTableDedupEntryGlobal.call_mut SHARDS OFFSETS long x = _
      unfold dedup_named.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared23UsizeHashTableDedupEntryGlobal.call_mut
      cases long <;> simp [hashbrown_1.table.HashTableTGlobal.with_capacity])
  -- The lists of writes, if Bald keeps them.
  have lists : Ends (core.bool.Bool.then (dedup_named.closure_1.closure_5.Insts.CoreOpsFunctionFnOnceTupleVecVecMergeWrite SHARDS OFFSETS) many caps)
      fun w => ∀ v, w = some v → v.val.length = nnames.val := by
    cases many with
    | false => exact Ends.ret (by simp)
    | true =>
      obtain ⟨v,run,size,_⟩ := slice_collects caps.deref (dedup_named.closure_1.closure_5.closure.Insts.CoreOpsFunctionFnMutTupleShared25UsizeVecMergeWrite SHARDS OFFSETS) ()
        (P := fun _ => True) (fun x _ => ⟨_,rfl,trivial⟩)
      refine ⟨some v,?_,fun w eq => by cases eq; rw [size,read_vec]; exact one⟩
      unfold core.bool.Bool.then
      simp only [ite_true]
      refine (Straight.pass (x := v) ?_ _).trans rfl
      show dedup_named.closure_1.closure_5.Insts.CoreOpsFunctionFnOnceTupleVecVecMergeWrite.call_once SHARDS OFFSETS caps () = _
      unfold dedup_named.closure_1.closure_5.Insts.CoreOpsFunctionFnOnceTupleVecVecMergeWrite.call_once
      simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
      exact run
  have opens (c : Std.Usize) (fits : 2 * c.val ≤ fragments ∨ c.val < 2^28) : ∃ t, long_table.Table.with_capacity c = ok t ∧ Open t fragments := by
    obtain ⟨t,run,open_,_⟩ := new_open all c fits
    exact ⟨t,run,open_⟩
  obtain ⟨lists_,lists_ran,lists_long⟩ := lists
  -- Estimates of the scan are used in some cases only.
  have filtered (b : Bool) (o : Option (alloc.vec.Vec (Slice Std.U8 × alloc.vec.Vec bald_cardinality.Cardinality))) :
      core.option.Option.filter (dedup_named.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared26Shared23VecPairShared24SliceU8VecCardinalityBool SHARDS OFFSETS) o b =
        ok (if b = true ∧ SHARDS = LARGE_MERGE_SHARDS then o else none) := by
    cases o with
    | none => simp [core.option.Option.filter]
    | some es =>
      simp only [core.option.Option.filter]
      show (dedup_named.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared26Shared23VecPairShared24SliceU8VecCardinalityBool.call_once SHARDS OFFSETS b es >>= _) = _
      unfold dedup_named.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared26Shared23VecPairShared24SliceU8VecCardinalityBool.call_once
      cases b <;> by_cases large : SHARDS = LARGE_MERGE_SHARDS <;> simp [large]
  have skips (o) := (filtered false o).trans (by rw [ite_eq_right (by simp)])
  refine ⟨sizes.deref,ones.deref,by rw [read_vec]; exact sizes_is,by rw [read_vec]; exact ones_is,?_,?_⟩
  · obtain ⟨tabs,tabs_,_⟩ := blank true
    have empty : Slice Cell := Slice.from [] (by simp)
    cases estimate with
    | false =>
      obtain ⟨t,t_,size,opens_⟩ := slice_collects caps.deref (dedup_named.closure_1.closure_4.Insts.CoreOpsFunctionFnMutTupleShared23UsizeTable SHARDS OFFSETS) ()
        (P := fun t => Open t fragments) (fun c mem => by
          obtain ⟨t,run,open_⟩ := opens c (small c (by rw [read_vec] at mem; exact mem))
          refine ⟨t,?_,open_⟩
          show dedup_named.closure_1.closure_4.Insts.CoreOpsFunctionFnMutTupleShared23UsizeTable.call_mut SHARDS OFFSETS () c = _
          unfold dedup_named.closure_1.closure_4.Insts.CoreOpsFunctionFnMutTupleShared23UsizeTable.call_mut
          rw [run]; simp)
      refine ⟨⟨t,data.deref,empty,lists_,hashed2⟩,by rw [size,read_vec]; exact one,opens_,lists_long,fun words exact ⟨r,ran⟩ => ?_⟩
      suffices Ends _ fun _ => True from Returns.of this
      unfold dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call
      simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
      refine Ends.take tabs_ (Ends.take (x := scanned) rfl (Ends.take (x := none) (skips scanned) ?_))
      refine Ends.take t_ (Ends.take sizes_ (Ends.take ones_ (Ends.take lists_ran ?_)))
      simp only [lift,bind_ok]
      simp only [writable,uncurry,ite_true,Bool.false_eq_true,ite_false]
      exact Ends.take ran (Ends.ret trivial)
    | true =>
      -- The sketches or the estimates give the capacities.
      have zero : 2 * (0#usize : Std.Usize).val ≤ fragments ∨ (0#usize : Std.Usize).val < 2^28 := .inr (by simp)
      obtain ⟨t0,t0_,open0⟩ := opens 0#usize zero
      by_cases use : (if (true : Bool) = true ∧ SHARDS = LARGE_MERGE_SHARDS then scanned else none) = none
      · obtain ⟨sk,sk_,sk_size⟩ := sketches
        obtain ⟨t,t_,size,opens_⟩ := slice_collects sk.deref (dedup_named.closure_1.closure_3.Insts.CoreOpsFunctionFnMutTupleShared23CardinalityTable SHARDS OFFSETS) ()
          (P := fun t => Open t fragments) (fun c mem => by
            refine ⟨t0,?_,open0⟩
            show dedup_named.closure_1.closure_3.Insts.CoreOpsFunctionFnMutTupleShared23CardinalityTable.call_mut SHARDS OFFSETS () c = _
            unfold dedup_named.closure_1.closure_3.Insts.CoreOpsFunctionFnMutTupleShared23CardinalityTable.call_mut
            simp only [bald_cardinality.Cardinality.capacity,bind_ok,t0_])
        refine ⟨⟨t,data.deref,empty,lists_,hashed2⟩,by rw [size,read_vec]; exact sk_size,opens_,lists_long,fun words exact ⟨r,ran⟩ => ?_⟩
        suffices Ends _ fun _ => True from Returns.of this
        unfold dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call
        simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
        refine Ends.take tabs_ (Ends.take (x := scanned) rfl (Ends.take (x := none) ((filtered true scanned).trans (congrArg ok use)) ?_))
        refine Ends.take (x := t) ?_ (Ends.take sizes_ (Ends.take ones_ (Ends.take lists_ran ?_)))
        · dsimp only
          exact (Straight.pass sk_ _).trans t_
        simp only [lift,bind_ok]
        simp only [writable,uncurry,ite_true,Bool.false_eq_true,ite_false]
        exact Ends.take ran (Ends.ret trivial)
      · obtain ⟨es,is⟩ := Option.ne_none_iff_exists'.mp use
        have from_ : scanned = some es := by
          split at is
          · exact is
          · cases is
        obtain ⟨t,t_,size,opens_⟩ := slice_collects names.deref (dedup_named.closure_1.closure_2.Insts.CoreOpsFunctionFnMutTupleShared23Shared24SliceU8Table SHARDS OFFSETS) (es,sh,total)
          (P := fun t => Open t fragments) (fun c mem => by
            refine ⟨t0,?_,open0⟩
            show dedup_named.closure_1.closure_2.Insts.CoreOpsFunctionFnMutTupleShared23Shared24SliceU8Table.call_mut SHARDS OFFSETS (es,sh,total) c = _
            unfold dedup_named.closure_1.closure_2.Insts.CoreOpsFunctionFnMutTupleShared23Shared24SliceU8Table.call_mut
            simp only [core.slice.Slice.iter,bind_ok]
            obtain ⟨⟨o,j⟩,found,mine⟩ := slice_finds es.deref (dedup_named.closure_1.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared32Shared29PairShared30SliceU8VecCardinalityBool SHARDS OFFSETS) c
              (fun x _ => ⟨decide (x.1.val = c.val),by
                obtain ⟨a,b⟩ := x
                show dedup_named.closure_1.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared32Shared29PairShared30SliceU8VecCardinalityBool.call_mut SHARDS OFFSETS c (a,b) = _
                unfold dedup_named.closure_1.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared32Shared29PairShared30SliceU8VecCardinalityBool.call_mut
                simp [same_name]⟩)
            refine (Straight.pass found _).trans ?_
            have : core.option.Option.map_or (dedup_named.closure_1.closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared29PairShared30SliceU8VecCardinalityUsize SHARDS OFFSETS) o 0#usize (sh,total) = ok 0#usize := by
              cases o with
              | none => rfl
              | some e =>
                have mem := mine e rfl
                rw [read_vec] at mem
                show dedup_named.closure_1.closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared29PairShared30SliceU8VecCardinalityUsize.call_once SHARDS OFFSETS (sh,total) e = _
                unfold dedup_named.closure_1.closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared29PairShared30SliceU8VecCardinalityUsize.call_once
                obtain ⟨known_,shards⟩ := e
                refine (Straight.pass (vec_index (List.getElem?_eq_getElem (known es from_ _ mem))) _).trans ?_
                exact sampled_hint _ _
            exact (Straight.pass this _).trans ((Straight.pass t0_ _).trans rfl))
        refine ⟨⟨t,data.deref,empty,lists_,hashed2⟩,by rw [size,read_vec]; exact two,opens_,lists_long,fun words exact ⟨r,ran⟩ => ?_⟩
        suffices Ends _ fun _ => True from Returns.of this
        unfold dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call
        simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
        refine Ends.take tabs_ (Ends.take (x := scanned) rfl (Ends.take (x := some es) ((filtered true scanned).trans (congrArg ok is)) ?_))
        refine Ends.take t_ (Ends.take sizes_ (Ends.take ones_ (Ends.take lists_ran ?_)))
        simp only [lift,bind_ok]
        simp only [writable,uncurry,ite_true,Bool.false_eq_true,ite_false]
        exact Ends.take ran (Ends.ret trivial)
  · obtain ⟨tabs,tabs_,size,_⟩ := blank false
    refine ⟨⟨tabs,data.deref,Slice.from [] (by simp),lists_⟩,by rw [size,read_vec]; exact one,lists_long,fun words exact ⟨r,ran⟩ => ?_⟩
    suffices Ends _ fun _ => True from Returns.of this
    unfold dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
    refine Ends.take tabs_ (Ends.take (x := scanned) rfl (Ends.take (x := none) (skips scanned) ?_))
    refine Ends.take (x := alloc.vec.Vec.new long_table.Table) rfl (Ends.take sizes_ (Ends.take ones_ (Ends.take lists_ran ?_)))
    simp only [lift,bind_ok]
    simp only [writable,uncurry,ite_true,Bool.false_eq_true,ite_false]
    exact Ends.take ran (Ends.ret trivial)

#print axioms sketches_end
#print axioms sampled_hint
#print axioms shard_starts
#print axioms maps_yield
#print axioms slice_collects
end bald_layout_bin_merge_dedup
