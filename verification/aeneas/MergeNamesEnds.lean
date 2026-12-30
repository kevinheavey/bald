import MergeNamesJoin
import MergeProbe
import MergeNamedEnds

/-! That `merge_names` returns, if `read_header` does. Some of the headers may be errors. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_names
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_dedup (Ends.take Returns Returns.step Returns.of push_returns read_slice write_slice range_returns next_range at_slice)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem mut_returns {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} (lt : i.val < v.val.length) :
    Returns (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i) := bald_layout_bin_merge_dedup.got_mut_returns lt

theorem find_returns {T : Type} (inst : core.ops.function.Fn T Std.Usize Key) (m : NameIndex) (group : T) (key : Key) (len : Std.Usize)
    (each : ∀ i : Std.Usize, i.val < len.val → Returns (inst.call group i)) : Returns (NameIndex.find inst m len group key) := by
  classical
  obtain ⟨mbind,«name»⟩ := key
  suffices Ends _ fun _ => True from Returns.of this
  unfold NameIndex.find
  have low : (core.cmp.impls.OrdUsize.min len LINEAR).val ≤ len.val := by simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  refine Ends.take (x := core.cmp.impls.OrdUsize.min len LINEAR) rfl ?_
  generalize core.cmp.impls.OrdUsize.min len LINEAR = bound at low ⊢
  obtain ⟨xs,yields,places⟩ := Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.range 0#usize bound
  have places : xs.map UScalar.val = List.range bound.val := by rw [places,List.range_eq_range']; simp
  have call (x : Std.Usize) (mx : x ∈ xs) : ∃ b, NameIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool.call_mut inst (group,mbind,«name») x = ok (b,(group,mbind,«name»)) := by
    have lt : x.val < bound.val := by have := List.mem_map_of_mem (f := UScalar.val) mx; rw [places,List.mem_range] at this; exact this
    obtain ⟨⟨a,b⟩,run⟩ := each x (by omega)
    unfold NameIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool.call_mut
    by_cases one : a = mbind
    · exact ⟨decide (b.val = «name».val),(Straight.pass run _).trans (by
        show (if a = mbind then _ else _) = _
        rw [ite_eq_left one]
        exact (Straight.pass (x := decide (b.val = «name».val)) rfl _).trans rfl)⟩
    · exact ⟨false,(Straight.pass run _).trans (by
        show (if a = mbind then _ else _) = _
        rw [ite_eq_right one]; rfl)⟩
  obtain ⟨j,run,_⟩ := yields.find (NameIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool inst) (group,mbind,«name»)
    (fun x => if h : x ∈ xs then (call x h).choose else false) (fun x mx => by rw [dite_eq_left mx]; exact (call x mx).choose_spec)
  refine Ends.take run ?_
  generalize xs.find? _ = o
  cases o with
  | some x => exact Ends.ret trivial
  | none =>
    change Ends (ite _ _ _) _
    split
    · exact Ends.ret trivial
    · obtain ⟨e,put,entry,insert,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec _ m (mbind,«name») len (same_key (mbind,«name»))
      exact Ends.take entry (Ends.take insert (Ends.ret trivial))

theorem chunk_returns (c : ChunkNames) (h : Header) (own : Option Std.Usize) (good : Indexed c.index_of (c.stats.val.map keyOf)) (few : c.stats.val.length < Std.Usize.max)
    (frags : total (c.stats.val.map fragRow) + (own.map (·.val)).getD 0 ≤ Std.Usize.max)
    (bytes : total (c.stats.val.map byteRow) + (own.map fun _ => h.size.val).getD 0 < 2^64) : Returns (ChunkNames.add c h own) := by
  suffices Ends _ fun _ => True from Returns.of this
  unfold ChunkNames.add
  dsimp only
  have call (i : Std.Usize) (x : NameStats) (at_ : c.stats.val[i.val]? = some x) : ChunkNames.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call c.stats i = ok (keyOf x) := by
    unfold ChunkNames.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call
    rw [vec_at at_]
    simp [keyOf]
  obtain ⟨⟨slot,index⟩,found⟩ := find_returns ChunkNames.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8 c.index_of c.stats (h.meta.mbind,h.name) (alloc.vec.Vec.len c.stats) (fun i lt =>
    ⟨_,call i _ (List.getElem?_eq_getElem (by simpa using lt))⟩)
  have find := find_sound _ c.index_of _ (h.meta.mbind,h.name) good _ (by simp) (fun i k here => by obtain ⟨x,at_,rfl⟩ := map_at here; exact call i x at_) _ found
  refine Ends.take found ?_
  dsimp only [uncurry] at find ⊢
  have row : ∃ (v : alloc.vec.Vec NameStats) (s : NameStats), (if slot = alloc.vec.Vec.len c.stats then alloc.vec.Vec.push c.stats
      ({ «name» := h.name, «meta» := h.meta, align := 1#u64, frags := 0#usize, bytes := 0#u64, alloc := false } : NameStats) else ok c.stats) = ok v ∧
      v.val[slot.val]? = some s ∧ s.frags.val ≤ total (c.stats.val.map fragRow) ∧ s.bytes.val ≤ total (c.stats.val.map byteRow) := by
    rcases find with ⟨old,_⟩ | ⟨new,_⟩
    · obtain ⟨x,at_,_⟩ := map_at old
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      refine ⟨c.stats,x,ite_eq_right (fun e => by have := congrArg UScalar.val e; simp at this; omega),at_,?_,?_⟩
      · exact total_mem (k := keyOf x) (a := traitOf x) (by rw [List.getElem?_map,at_]; rfl)
      · exact total_mem (k := keyOf x) (a := traitOf x) (by rw [List.getElem?_map,at_]; rfl)
    · rw [List.length_map] at new
      obtain ⟨v,push⟩ := push_returns (v := c.stats) (x := ({ «name» := h.name, «meta» := h.meta, align := 1#u64, frags := 0#usize, bytes := 0#u64, alloc := false } : NameStats)) few
      exact ⟨v,{ «name» := h.name, «meta» := h.meta, align := 1#u64, frags := 0#usize, bytes := 0#u64, alloc := false },(ite_eq_left (UScalar.eq_of_val_eq (by simp [new]))).trans push,by rw [pushed _ push,new]; simp,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨v,s,v_,at_,f0,b0⟩ := row
  refine Ends.take v_ ?_
  obtain ⟨⟨s',back⟩,taken⟩ := mut_returns (v := v) (i := slot) (List.getElem?_eq_some_iff.mp at_).1
  have here := (got_mut _ taken).1
  dsimp only at here
  rw [at_] at here
  obtain rfl := Option.some.inj here
  refine Ends.take taken (Ends.take rfl (Ends.take rfl ?_))
  obtain ⟨flag,flag_⟩ : ∃ f, bald_elf_types.SHF_ALLOC = ok f := by unfold bald_elf_types.SHF_ALLOC; exact ⟨_,Straight.shl _ _ ⟨by decide,by decide⟩⟩
  refine Ends.take flag_ (Ends.take rfl ?_)
  cases own with
  | none => exact Ends.ret trivial
  | some n =>
    simp only [Option.map_some,Option.getD_some] at frags bytes
    obtain ⟨f1,run,wraps,_⟩ := Straight.plusSize s.frags n (by omega)
    obtain ⟨b1,run',wraps',_⟩ := Straight.plus64 s.bytes h.size (by scalar_tac)
    exact Ends.take (x := f1) (by first | exact run | exact congrArg ok wraps) (Ends.take (x := b1) (by first | exact run' | exact congrArg ok wraps') (Ends.ret trivial))

theorem group_returns (g : NameGroups) (s : NameStats) {rows : List Row} (h : Grouped g rows) (few : rows.length < 2^32 - 1)
    (frags : total rows + s.frags.val ≤ Std.Usize.max) (bytes : g.representative_bytes.val + s.bytes.val < 2^64) : Returns (NameGroups.add g s) := by
  suffices Ends _ fun _ => True from Returns.of this
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have size : g.names.val.length = rows.length := by rw [h.names]; simp
  have size1 : g.name_meta.val.length = rows.length := by have := congrArg List.length h.meta_; simpa using this
  have size2 : g.name_align.val.length = rows.length := by have := congrArg List.length h.align; simpa using this
  have size3 : g.representative_frags_by_name.val.length = rows.length := by have := congrArg List.length h.frags; simpa using this
  have size4 : g.name_alloc.val.length = rows.length := by rw [h.alloc,List.length_map]
  unfold NameGroups.add
  dsimp only
  have call (i : Std.Usize) (x : Row) (at_ : rows[i.val]? = some x) : NameGroups.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call (g.names,g.name_meta) i = ok x.1 := by
    have one : g.names.val[i.val]? = some x.1.2 := by rw [h.names,List.getElem?_map,at_]; rfl
    obtain ⟨m,two,eq⟩ := map_at (show (g.name_meta.val.map (·.mbind))[i.val]? = some x.1.1 by rw [h.meta_,List.getElem?_map,at_]; rfl)
    unfold NameGroups.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call
    change (do let mm : MergeMetadata ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice MergeMetadata) g.name_meta i
               let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice Std.U8)) g.names i
               ok (mm.mbind,s)) = _
    simp only [vec_at one,vec_at two,bind_tc_ok,eq]
  obtain ⟨⟨slot,index⟩,found⟩ := find_returns NameGroups.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8 g.index_of (g.names,g.name_meta) (keyOf s) (alloc.vec.Vec.len g.names) (fun i lt =>
    ⟨_,call i _ (List.getElem?_eq_getElem (by rw [← size]; simpa using lt))⟩)
  have find := find_sound _ g.index_of _ (keyOf s) h.index _ (by simp [size]) (fun i k here => by obtain ⟨x,at_,rfl⟩ := map_at here; exact call i x at_) _ found
  refine Ends.take found ?_
  dsimp only [uncurry] at find ⊢
  have five : ∃ (a : alloc.vec.Vec (Slice Std.U8)) (b : alloc.vec.Vec MergeMetadata) (c : alloc.vec.Vec Std.U64) (d : alloc.vec.Vec Std.Usize) (e : alloc.vec.Vec Bool),
      (if slot = alloc.vec.Vec.len g.names then do
        let v5 ← alloc.vec.Vec.push g.names s.name
        let v6 ← alloc.vec.Vec.push g.name_meta s.meta
        let v7 ← alloc.vec.Vec.push g.name_align 1#u64
        let v8 ← alloc.vec.Vec.push g.representative_frags_by_name 0#usize
        let v9 ← alloc.vec.Vec.push g.name_alloc false
        ok (v5,v6,v7,v8,v9)
      else ok (g.names,g.name_meta,g.name_align,g.representative_frags_by_name,g.name_alloc)) = ok (a,b,c,d,e) ∧
      slot.val < b.val.length ∧ slot.val < c.val.length ∧ slot.val < e.val.length ∧ ∃ x : Std.Usize, d.val[slot.val]? = some x ∧ x.val ≤ total rows := by
    rcases find with ⟨old,_⟩ | ⟨new,_⟩
    · obtain ⟨⟨k,a,m⟩,at_,_⟩ := map_at old
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨x,x_,eq⟩ := map_at (show (g.representative_frags_by_name.val.map (·.val))[slot.val]? = some m by rw [h.frags,List.getElem?_map,at_]; rfl)
      exact ⟨_,_,_,_,_,ite_eq_right (fun e => by have := congrArg UScalar.val e; simp at this; omega),by omega,by omega,by omega,x,x_,by rw [eq]; exact total_mem at_⟩
    · rw [List.length_map] at new
      obtain ⟨a,pa⟩ := push_returns (v := g.names) (x := s.name) (by omega)
      obtain ⟨b,pb⟩ := push_returns (v := g.name_meta) (x := s.meta) (by omega)
      obtain ⟨c,pc⟩ := push_returns (v := g.name_align) (x := 1#u64) (by omega)
      obtain ⟨d,pd⟩ := push_returns (v := g.representative_frags_by_name) (x := 0#usize) (by omega)
      obtain ⟨e,pe⟩ := push_returns (v := g.name_alloc) (x := false) (by omega)
      refine ⟨a,b,c,d,e,(ite_eq_left (UScalar.eq_of_val_eq (by simp [new,size]))).trans ((Straight.pass pa _).trans ((Straight.pass pb _).trans ((Straight.pass pc _).trans
        ((Straight.pass pd _).trans ((Straight.pass pe _).trans rfl))))),?_,?_,?_,0#usize,?_,Nat.zero_le _⟩
      · rw [pushed _ pb]; simp; omega
      · rw [pushed _ pc]; simp; omega
      · rw [pushed _ pe]; simp; omega
      · rw [pushed _ pd,new,← size3]; simp
  obtain ⟨a,b,c,d,e,five_,l1,l2,l3,x,x_,most⟩ := five
  refine Ends.take five_ ?_
  dsimp only [uncurry]
  obtain ⟨⟨m1,b1⟩,t1⟩ := mut_returns l2
  obtain ⟨⟨m2,b2⟩,t2⟩ := mut_returns l1
  obtain ⟨⟨m3,b3⟩,t3⟩ := mut_returns (List.getElem?_eq_some_iff.mp x_).1
  obtain ⟨⟨m4,b4⟩,t4⟩ := mut_returns l3
  have here := (got_mut _ t3).1
  dsimp only at here
  rw [x_] at here
  obtain rfl := Option.some.inj here
  obtain ⟨f1,run,wraps,_⟩ := Straight.plusSize x s.frags (by omega)
  obtain ⟨b1',run',wraps',_⟩ := Straight.plus64 g.representative_bytes s.bytes (by scalar_tac)
  have low : slot.val < 2^32 := by
    rcases find with ⟨old,_⟩ | ⟨new,_⟩
    · have := (List.getElem?_eq_some_iff.mp old).1; rw [List.length_map] at this; omega
    · rw [List.length_map] at new; omega
  have number : Returns (MergeNameId.from_usize_unchecked slot) := by
    suffices Ends _ fun _ => True from Returns.of this
    unfold MergeNameId.from_usize_unchecked
    first
      | exact Ends.take rfl (Ends.take (Straight.holds _ (by
          rw [UScalar.le_equiv,show (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = core.num.U32.MAX.val from bald_layout_bin_merge_dedup.small_size _]
          have : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
          omega)) (Ends.take rfl (Ends.ret trivial)))
      | exact Ends.take rfl (Ends.ret trivial)
  obtain ⟨ni,number⟩ := number
  exact Ends.take (vec_at (List.getElem?_eq_getElem l2)) (Ends.take rfl (Ends.take t1 (Ends.take t2 (Ends.take rfl (Ends.take t3 (Ends.take (x := f1) (by first | exact run | exact congrArg ok wraps) (Ends.take t4 (Ends.take (x := b1') (by first | exact run' | exact congrArg ok wraps') (Ends.take number (Ends.ret trivial))))))))))

theorem item_returns {T : Type} (it : alloc.vec.into_iter.IntoIter T) : Returns (alloc.vec.into_iter.IteratorIntoIter.next it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> exact ⟨_,rfl⟩

theorem add_chunk_returns (g : NameGroups) (stats : alloc.vec.Vec NameStats) {rows : List Row} (h : Grouped g rows) (few : rows.length + stats.val.length < 2^32)
    (frags : total rows + total (stats.val.map fragRow) ≤ Std.Usize.max) (bytes : g.representative_bytes.val + total (stats.val.map byteRow) < 2^64) :
    Returns (NameGroups.add_chunk g stats) := by
  suffices Ends _ fun _ => True from Returns.of this
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  unfold NameGroups.add_chunk
  refine Ends.take (x := stats) rfl (Ends.step (mid := fun _ => True) ?_ fun _ _ => Ends.ret trivial)
  unfold NameGroups.add_chunk_loop
  refine Ends.loops (fun x => ∃ before rows', NumbersState g rows stats.val x before rows') (fun x => x.2.2.val.length) ?_
    ⟨[],rows,by simp,h,.refl _,⟨by simp [alloc.vec.Vec.with_capacity],fun j s at_ => by simp at at_⟩,by simp [total],by simp [total],by simp,fun _ all _ => all⟩
  rintro ⟨g1,numbers,rest⟩ here
  have after := numbers_step g stats few frags bytes _ here
  obtain ⟨before,rows1,cut,grouped,keeps,joined,f1,b1,l1,_⟩ := here
  dsimp only at cut grouped joined b1 after
  dsimp only [uncurry]
  suffices Ends (NameGroups.add_chunk_loop.body g1 numbers rest) fun r => ∀ y, r = cont y → y.2.2.val.length < rest.val.length by
    obtain ⟨r,run,less⟩ := this
    have := after r run
    refine ⟨r,run,?_⟩
    cases r with
    | cont y => exact ⟨this,less y rfl⟩
    | done y => trivial
  unfold NameGroups.add_chunk_loop.body
  refine (item_returns rest).step fun x next => ?_
  have next := next_item x next
  obtain ⟨o,rest1⟩ := x
  dsimp only at next
  rcases next with ⟨rfl,end_⟩ | ⟨s,t,is,rfl,rest_⟩
  · exact Ends.ret (by simp)
  · rw [is] at cut
    have f2 : total (stats.val.map fragRow) = total (before.map fragRow) + (s.frags.val + total (t.map fragRow)) := by rw [cut,total_append]; simp [total,fragRow]
    have b2 : total (stats.val.map byteRow) = total (before.map byteRow) + (s.bytes.val + total (t.map byteRow)) := by rw [cut,total_append]; simp [total,byteRow]
    have l2 : stats.val.length = before.length + (t.length + 1) := by rw [cut]; simp
    refine (group_returns g1 s grouped (by omega) (by omega) (by omega)).step fun added _ => (push_returns (by rw [joined.1]; omega)).step fun numbers1 _ => Ends.ret fun y eq => ?_
    cases eq
    dsimp only
    rw [is,rest_]
    simp

theorem join_chunks_returns (chunks : alloc.vec.Vec (alloc.vec.Vec NameStats)) (few : (chunks.val.map (·.val.length)).sum < 2^32) (frags : grand fragRow chunks.val ≤ Std.Usize.max)
    (bytes : grand byteRow chunks.val < 2^64) : Returns (join_chunks chunks) := by
  suffices Ends _ fun _ => True from Returns.of this
  unfold join_chunks
  let g0 : NameGroups := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#u64,⟨[]⟩⟩
  have empty : Grouped g0 [] := ⟨by simp [g0,alloc.vec.Vec.new],by simp [g0,alloc.vec.Vec.new],by simp [g0,alloc.vec.Vec.new],by simp [g0,alloc.vec.Vec.new],by simp [g0,alloc.vec.Vec.new],by simp [g0,alloc.vec.Vec.new],by simpa using indexed_empty⟩
  refine Ends.take (x := g0) (by
    unfold NameGroups.Insts.CoreDefaultDefault.default NameIndex.Insts.CoreDefaultDefault.default
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,bind_ok]
    rfl) (Ends.take (x := chunks) rfl (Ends.step (mid := fun _ => True) ?_ fun _ _ => Ends.ret trivial))
  unfold join_chunks_loop
  refine Ends.loops (fun x => ∃ before rows, GroupsState chunks.val x before rows) (fun x => x.2.2.val.length) ?_
    ⟨[],[],by simp,empty,⟨by simp [alloc.vec.Vec.with_capacity],fun j s at_ => by simp at at_⟩,by simp [total,grand],by simp [grand,g0],by simp,fun _ _ r mr => by simp at mr⟩
  rintro ⟨g1,remap,rest⟩ here
  have after := groups_step chunks few frags bytes _ here
  obtain ⟨before,rows1,cut,grouped,joined,f1,b1,l1,_⟩ := here
  dsimp only at cut grouped joined b1 after
  dsimp only [uncurry]
  suffices Ends (join_chunks_loop.body g1 remap rest) fun r => ∀ y, r = cont y → y.2.2.val.length < rest.val.length by
    obtain ⟨r,run,less⟩ := this
    have := after r run
    refine ⟨r,run,?_⟩
    cases r with
    | cont y => exact ⟨this,less y rfl⟩
    | done y => trivial
  unfold join_chunks_loop.body
  refine (item_returns rest).step fun x next => ?_
  have next := next_item x next
  obtain ⟨o,rest1⟩ := x
  dsimp only at next
  rcases next with ⟨rfl,end_⟩ | ⟨c,t,is,rfl,rest_⟩
  · exact Ends.ret (by simp)
  · rw [is] at cut
    have f2 : grand fragRow chunks.val = grand fragRow before + (total (c.val.map fragRow) + grand fragRow t) := by rw [cut,grand_append]; simp [grand]
    have b2 : grand byteRow chunks.val = grand byteRow before + (total (c.val.map byteRow) + grand byteRow t) := by rw [cut,grand_append]; simp [grand]
    have l2 : (chunks.val.map (·.val.length)).sum = (before.map (·.val.length)).sum + (c.val.length + (t.map (·.val.length)).sum) := by rw [cut]; simp
    have l3 : chunks.val.length = before.length + (t.length + 1) := by rw [cut]; simp
    have := chunks.slice.property
    refine (add_chunk_returns g1 c grouped (by omega) (by omega) (by omega)).step fun added _ => (push_returns (by
      rw [joined.1]
      have : chunks.val.length ≤ Std.Usize.max := chunks.slice.property
      omega)).step fun remap1 _ => Ends.ret fun y eq => ?_
    cases eq
    dsimp only
    rw [is,rest_]
    simp

theorem error_returns {T : Type} (e : anyhow.Error) :
    Returns (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame anyhow.Error) (core.result.Result.Err e)) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  exact ⟨_,(Straight.pass (x := e) rfl _).trans rfl⟩

/-- What reading the headers needs of its inputs. -/
structure Readable (inp : NameInputs) : Prop where
  headers : ∀ s ∈ inp.merge_inputs.val, Returns (read_header inp.storage inp.files s inp.naming)
  one : inp.representatives.val.length = inp.merge_inputs.val.length
  two : inp.fragments.val.length = inp.merge_inputs.val.length

theorem read_chunk_returns (self : NameInputs) (ready : Readable self) (first : Std.Usize) (aligns : Slice Std.U64) (data : Slice (Slice Std.U8)) (locals : Slice Std.U32)
    (one : data.val.length = aligns.val.length) (two : locals.val.length = aligns.val.length) (small : first.val + aligns.val.length < 2^32)
    (inside : first.val + aligns.val.length ≤ self.merge_inputs.val.length) (room : Room self first.val aligns.val.length) :
    Returns (self.read_chunk first aligns data locals ⟨alloc.vec.Vec.new _,⟨[]⟩⟩) := by
  suffices Ends _ fun _ => True from Returns.of this
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  unfold NameInputs.read_chunk
  refine Ends.step (mid := fun _ => True) ?_ fun _ _ => Ends.ret trivial
  unfold NameInputs.read_chunk_loop
  refine Ends.loops (fun x => ∃ hs, ChunkState self first.val aligns.val data.val x hs) (fun x => x.2.2.2.2.end.val - x.2.2.2.2.start.val) ?_
    ⟨[],Nat.zero_le _,rfl,by simp,by simp,by simp,two,⟨fun j h at_ => by simp at at_,by simpa [alloc.vec.Vec.new] using indexed_empty,fun j h at_ => by simp at at_,
      fun _ _ r mr => by simp [alloc.vec.Vec.new] at mr,by simp [total,tally,alloc.vec.Vec.new],by simp [total,tally,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩⟩
  rintro ⟨aligns1,data1,locals1,found,range⟩ here
  have after := chunk_step self first aligns data one small room _ here
  obtain ⟨hs,within,at_,stop,h1,h2,h3,known⟩ := here
  dsimp only at at_ stop h1 h2 h3 known after
  dsimp only [uncurry]
  have long1 : aligns1.val.length = aligns.val.length := by rw [h1]; simp; omega
  have long2 : data1.val.length = aligns.val.length := by rw [h2]; simp; omega
  suffices Ends (NameInputs.read_chunk_loop.body self.storage self.files self.merge_inputs self.naming self.representatives self.fragments first aligns1 data1 locals1 found range) fun r =>
      ∀ y, r = cont y → y.2.2.2.2.end.val - y.2.2.2.2.start.val < range.end.val - range.start.val by
    obtain ⟨r,run,less⟩ := this
    have := after r run
    refine ⟨r,run,?_⟩
    cases r with
    | cont y => exact ⟨this,less y rfl⟩
    | done y => trivial
  unfold NameInputs.read_chunk_loop.body
  dsimp only
  refine (range_returns range).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none => exact Ends.ret (by simp)
  | some k =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    obtain ⟨si,run,wraps,sum⟩ := Straight.plusSize first range.start (by omega)
    refine Ends.take (x := si) (by first | exact run | exact congrArg ok wraps) ?_
    have inputs_ : si.val < self.merge_inputs.val.length := by omega
    refine (read_slice (v := self.merge_inputs) inputs_).step fun s s_ => ?_
    have s_ := at_slice s s_
    obtain ⟨res,res_⟩ := ready.headers s (List.mem_of_getElem? s_)
    refine Ends.take res_ ?_
    cases res with
    | Err e => exact Ends.take rfl ((error_returns e).step fun _ _ => Ends.ret (by simp))
    | Ok h =>
      refine Ends.take rfl ?_
      refine (read_slice (v := self.representatives) (by rw [ready.one]; exact inputs_)).step fun id id_ => ?_
      have id_ := at_slice id id_
      obtain ⟨i,i_,i_is⟩ : ∃ i, bald_layout_bin_merge_core.MergeInputId.index id = ok i ∧ i.val = placeOf id := by
        obtain ⟨i,run,_⟩ := bald_layout_bin_merge_dedup.index_place id
        exact ⟨i,run,index_placeOf id i run⟩
      refine Ends.take i_ ?_
      have here : si.val = first.val + hs.length := by omega
      obtain ⟨own,own_run,own_⟩ : ∃ own, (if i = si then (do let i1 ← Slice.index_usize self.fragments si; ok (some i1)) else ok none) = ok own ∧ own = ownOf self si.val := by
        unfold ownOf
        rw [id_]
        by_cases eq : i = si
        · obtain ⟨f,f_⟩ := read_slice (v := self.fragments) (i := si) (by rw [ready.two]; exact inputs_)
          refine ⟨some f,(ite_eq_left eq).trans ((Straight.pass f_ _).trans rfl),?_⟩
          rw [at_slice f f_]
          dsimp only
          rw [ite_eq_left (by rw [← i_is,eq])]
        · refine ⟨none,ite_eq_right eq,?_⟩
          have ne : placeOf id ≠ si.val := fun e => eq (UScalar.eq_of_val_eq (i_is.trans e))
          split
          · rename_i r f one _
            cases one
            rw [ite_eq_right ne]
          · rfl
      refine Ends.take own_run ?_
      have reads := known.reads.more (h := h) (by rw [← here]; exact s_) res_
      obtain ⟨roomF,roomB⟩ := room (hs ++ [h]) (by simp; omega) reads
      rw [tally_append] at roomF roomB
      have f1 : tally (fragsOf self) (first.val + hs.length) [h] = (own.map (·.val)).getD 0 := by simp [tally,fragsOf,own_,here]
      have b1 : tally (bytesOf self) (first.val + hs.length) [h] = (own.map fun _ => h.size.val).getD 0 := by simp [tally,bytesOf,own_,here]
      refine (write_slice (v := aligns1) (by omega)).step fun _ _ => ?_
      refine Returns.step (m := store data1 range.start h.data) (by unfold store; exact write_slice (by omega)) fun _ _ => ?_
      refine (chunk_returns found h own known.index (by have := known.few; omega) (by rw [known.frags,← f1]; exact roomF) (by rw [known.bytes,← b1]; exact roomB)).step fun added _ => ?_
      refine Ends.take rfl ((write_slice (v := locals1) (by omega)).step fun _ _ => Ends.ret fun y eq => ?_)
      cases eq
      dsimp only
      rw [same]
      omega

theorem whole_returns {T : Type} {l : List T} (small : l.length ≤ Std.Usize.max) : ∃ s, NameInputs.read_all.whole l = ok s ∧ s.val = l := by
  unfold NameInputs.read_all.whole
  rw [dite_eq_left small]
  exact ⟨_,rfl,by simp⟩

theorem part_returns {T : Type} {l : List T} (small : l.length ≤ Std.Usize.max) : Returns (NameInputs.read_all.part l) := by
  unfold NameInputs.read_all.part
  rw [dite_eq_left small]
  exact ⟨_,rfl⟩

/-- The counts fit for any run of the inputs. A chunk is read although an earlier one has an error. -/
def Rooms (self : NameInputs) (first count : Nat) : Prop := ∀ k ≤ count, Room self (first + k) (count - k)

/-- The model of the loop over the chunks returns. -/
theorem go_returns (self : NameInputs) (ready : Readable self) : ∀ (n first : Nat) (aligns : List Std.U64) (data : List (Slice Std.U8)) (locals : List Std.U32), aligns.length ≤ n →
    data.length = aligns.length → locals.length = aligns.length → first + aligns.length < 2^32 → first + aligns.length ≤ self.merge_inputs.val.length → Rooms self first aligns.length →
    Ends (NameInputs.read_all.go self n first aligns data locals) fun r => r.2.1.val.length = aligns.length ∧ r.2.2.1.val.length = aligns.length ∧ r.2.2.2.val.length = aligns.length ∧
      ∀ chunks, r.1 = .Ok chunks → chunks.val.length ≤ aligns.length := by
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have done (first : Nat) (aligns : List Std.U64) (data : List (Slice Std.U8)) (locals : List Std.U32) (none_ : aligns = []) (one : data.length = aligns.length) (two : locals.length = aligns.length) :
      Ends (do
        let data ← NameInputs.read_all.whole data; let aligns ← NameInputs.read_all.whole aligns; let locals ← NameInputs.read_all.whole locals
        ok ((.Ok (alloc.vec.Vec.new _) : core.result.Result (alloc.vec.Vec (alloc.vec.Vec NameStats)) anyhow.Error),data,aligns,locals)) fun r => r.2.1.val.length = aligns.length ∧ r.2.2.1.val.length = aligns.length ∧
          r.2.2.2.val.length = aligns.length ∧ ∀ chunks, r.1 = .Ok chunks → chunks.val.length ≤ aligns.length := by
    subst none_
    obtain ⟨d,d_,d_is⟩ := whole_returns (l := data) (by simp at one; simp [one])
    obtain ⟨a,a_,a_is⟩ := whole_returns (l := ([] : List Std.U64)) (by simp)
    obtain ⟨l,l_,l_is⟩ := whole_returns (l := locals) (by simp at two; simp [two])
    exact Ends.take d_ (Ends.take a_ (Ends.take l_ (Ends.ret ⟨by rw [d_is]; exact one,by rw [a_is],by rw [l_is]; exact two,fun chunks is => by cases is; simp [alloc.vec.Vec.new]⟩)))
  intro n
  induction n with
  | zero =>
    intro first aligns data locals le one two _ _ _
    exact done first aligns data locals (List.length_eq_zero_iff.mp (by omega)) one two
  | succ n ih =>
    intro first aligns data locals le one two small inside room
    unfold NameInputs.read_all.go
    split
    · rename_i none_
      exact done first aligns data locals (by simpa using none_) one two
    · rename_i some_
      have some_ : 0 < aligns.length := List.length_pos_iff.mpr (by simpa using some_)
      obtain ⟨⟨a,aligns2⟩,ap⟩ := part_returns (l := aligns) (by omega)
      obtain ⟨⟨d,data2⟩,dp⟩ := part_returns (l := data) (by omega)
      obtain ⟨⟨l,locals2⟩,lp⟩ := part_returns (l := locals) (by omega)
      obtain ⟨a_,rfl⟩ := part_cut _ ap
      obtain ⟨d_,rfl⟩ := part_cut _ dp
      obtain ⟨l_,rfl⟩ := part_cut _ lp
      dsimp only at a_ d_ l_
      obtain ⟨i,ip⟩ : ∃ i, bald_par.index first = ok i := by unfold bald_par.index; exact ⟨_,dite_eq_left (by omega)⟩
      have i_ := index_same i ip
      have size : a.val.length = min 1024 aligns.length := by rw [a_,List.length_take]
      have part : Room self i.val a.val.length := by rw [i_]; exact fun hs few reads => room 0 (Nat.zero_le _) hs (by omega) reads
      have e1 : d.val.length = a.val.length := by rw [a_,d_]; simp [one]
      have e2 : l.val.length = a.val.length := by rw [a_,l_]; simp [two]
      obtain ⟨r,ran⟩ := read_chunk_returns self ready i a d l e1 e2 (by omega) (by omega) part
      obtain ⟨g1,g2,g3,good⟩ := read_chunk_sound self i a d l e1 e2 (by omega) part _ ran
      obtain ⟨res,d1,found,a1,l1⟩ := r
      dsimp only at g1 g2 g3 good
      refine Ends.take ap (Ends.take dp (Ends.take lp (Ends.take ip (Ends.take ran ?_))))
      dsimp only [uncurry]
      obtain ⟨⟨rest,data3,aligns3,locals3⟩,behind,m1,m2,m3,m4⟩ := ih (first + a1.val.length) (aligns.drop 1024) (data.drop 1024) (locals.drop 1024) (by rw [List.length_drop]; omega) (by simp [one]) (by simp [two])
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (by
          intro k le
          rw [List.length_drop] at le ⊢
          have := room (a1.val.length + k) (by omega)
          rw [show first + (a1.val.length + k) = first + a1.val.length + k by omega] at this
          exact fun hs few reads => this hs (by omega) reads)
      dsimp only at m1 m2 m3 m4
      rw [List.length_drop] at m1 m2 m3 m4
      obtain ⟨d4,d4_,d4_is⟩ := whole_returns (l := d1.val ++ data3.val) (by rw [List.length_append]; omega)
      obtain ⟨a4,a4_,a4_is⟩ := whole_returns (l := a1.val ++ aligns3.val) (by rw [List.length_append]; omega)
      obtain ⟨l4,l4_,l4_is⟩ := whole_returns (l := l1.val ++ locals3.val) (by rw [List.length_append]; omega)
      refine Ends.take behind (Ends.take d4_ (Ends.take a4_ (Ends.take l4_ ?_)))
      have s1 : d4.val.length = aligns.length := by rw [d4_is,List.length_append]; omega
      have s2 : a4.val.length = aligns.length := by rw [a4_is,List.length_append]; omega
      have s3 : l4.val.length = aligns.length := by rw [l4_is,List.length_append]; omega
      cases res with
      | Err e => exact Ends.ret ⟨s1,s2,s3,fun chunks no => by cases no⟩
      | Ok u =>
        cases rest with
        | Err e => exact Ends.ret ⟨s1,s2,s3,fun chunks no => by cases no⟩
        | Ok more =>
          have := m4 more rfl
          obtain ⟨all,all_⟩ : ∃ all, bald_par.vec (found.stats :: more.val) = ok all := by
            unfold bald_par.vec; exact ⟨_,dite_eq_left (by rw [List.length_cons]; omega)⟩
          exact Ends.take all_ (Ends.ret ⟨s1,s2,s3,fun chunks is => by cases is; rw [vec_same _ all_,List.length_cons]; omega⟩)

/-- `merge_names` returns, with the names or with the error of a header. -/
theorem merge_names_returns (par : bald_par.Par) (storage files inputs naming reps fragments) (few : inputs.val.length < 2^32)
    (ready : Readable ⟨storage,files,inputs,naming,reps,fragments⟩) (room : Rooms ⟨storage,files,inputs,naming,reps,fragments⟩ 0 inputs.val.length) :
    Returns (merge_names par storage files inputs naming reps fragments) := by
  suffices Ends _ fun _ => True from Returns.of this
  unfold merge_names
  have filled {T : Type} {clone : core.clone.Clone T} {x : T} (same : clone.clone x = ok x) : ∃ v, alloc.vec.from_elem_global clone x (Slice.len inputs) = ok v ∧ v.val.length = inputs.val.length := by
    obtain ⟨v,made,_,is⟩ := Straight.result (alloc.vec.from_elem_global_spec clone x (Slice.len inputs) same)
    exact ⟨v,made,by simpa using is⟩
  obtain ⟨aligns,aligns_,n1⟩ := filled (clone := core.clone.CloneU64) (x := 0#u64) rfl
  obtain ⟨data,data_,n2⟩ := filled (clone := Shared0T.Insts.CoreCloneClone (Slice Std.U8)) (x := Array.to_slice (Std.Array.empty Std.U8)) rfl
  obtain ⟨locals,locals_,n3⟩ := filled (clone := core.clone.CloneU32) (x := 0#u32) rfl
  refine Ends.take aligns_ (Ends.take rfl (Ends.take data_ (Ends.take locals_ (Ends.take rfl (Ends.take rfl (Ends.take rfl ?_))))))
  have room0 : Room ⟨storage,files,inputs,naming,reps,fragments⟩ 0 aligns.val.length := by rw [n1]; exact room 0 (Nat.zero_le _)
  obtain ⟨⟨res,d,a,l⟩,ran,_⟩ := go_returns _ ready _ 0 aligns.val data.val locals.val (le_refl _) (n2.trans n1.symm) (n3.trans n1.symm) (by omega) (by dsimp only; omega) (by rw [n1]; exact room)
  refine Ends.take ran ?_
  cases res with
  | Err e =>
    obtain ⟨r,made⟩ := error_returns (T := MergeNames) e
    exact Ends.take rfl ⟨r,made,trivial⟩
  | Ok chunks =>
    obtain ⟨hs,size,read⟩ := read_all_go _ _ 0 _ _ _ (le_refl _) (n2.trans n1.symm) (n3.trans n1.symm) (by omega) room0 _ ran chunks rfl
    dsimp only at read
    obtain ⟨roomF,roomB⟩ := room0 hs (by omega) read.reads
    obtain ⟨⟨g,remap⟩,join⟩ := join_chunks_returns chunks (by have := read.few; omega) (by rw [read.frags]; exact roomF) (by rw [read.bytes]; exact roomB)
    obtain ⟨rows,grouped,all,f1,b1⟩ := join_chunks_sound chunks (by have := read.few; omega) (by rw [read.frags]; exact roomF) (by rw [read.bytes]; exact roomB) _ join
    dsimp only at grouped all
    refine Ends.take rfl (Ends.take join ?_)
    dsimp only [uncurry]
    obtain ⟨ids,ids_⟩ := bald_layout_bin_merge_dedup.enumerate_collects merge_names.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5U32MergeNameId remap par l (fun k w at_ => by
      have lt : k.val < hs.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        have long := read.long
        rw [List.length_map] at long
        omega
      obtain ⟨c,t,a1,m1,c_,t_,row,le⟩ := read.spread k.val _ (List.getElem?_eq_getElem lt)
      obtain ⟨w',w_,eq⟩ := map_at t_
      rw [at_] at w_
      obtain rfl := Option.some.inj w_
      obtain ⟨v,v_,_,named⟩ := all.2 _ c c_
      obtain ⟨s,s_,row_⟩ := map_at row
      obtain ⟨ni,a2,m2,h1,h2,h3⟩ := named t s s_
      obtain ⟨q,q_,q_is⟩ := UScalar.div_spec k (y := NAME_CHUNK) (by unfold NAME_CHUNK; decide)
      have quot : q.val = k.val / 1024 := by rw [q_is]; unfold NAME_CHUNK; rfl
      suffices Ends _ fun _ => True from Returns.of this
      show Ends (merge_names.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5U32MergeNameId.call remap (k,w)) _
      unfold merge_names.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5U32MergeNameId.call
      exact Ends.take q_ (Ends.take (vec_at (by rw [quot]; exact v_)) (Ends.take rfl ⟨ni,vec_at (by rw [show (UScalar.cast .Usize w : Std.Usize).val = t by rw [bald_layout_bin_merge_dedup.small_size,eq]]; exact h1),trivial⟩)))
    exact Ends.take rfl (Ends.take rfl (Ends.take rfl (Ends.take ids_ (Ends.ret trivial))))

#print axioms find_returns
#print axioms chunk_returns
#print axioms group_returns
#print axioms join_chunks_returns
#print axioms read_chunk_returns
#print axioms go_returns
#print axioms merge_names_returns
end bald_layout_bin_merge_names
