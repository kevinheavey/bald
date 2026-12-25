import SortSerial
import PairSort

/-! `sort_by_position` returns the items in order: a permutation of what it got, on one thread and on many. -/
open Aeneas Aeneas.Std Result bald_bucket_sort SortParallel
namespace SortedItems
variable {T F : Type}

/-- The high bits of a position, from the lowest one on. -/
def slab (key : T → Std.U64) (shift : Nat) (lo : Nat) (x : T) : Nat := (key x).val / 2^shift - lo / 2^shift

theorem slab_mono {key : T → Std.U64} {shift lo : Nat} {a b : T} (h : (key a).val ≤ (key b).val) : slab key shift lo a ≤ slab key shift lo b :=
  Nat.sub_le_sub_right (Nat.div_le_div_right h) _

theorem shifted (x : Std.U64) (s : Std.U32) (h : s.val < 64) : ∃ z : Std.U64, x >>> s = ok z ∧ Std.U64.wrapping_shr x s = z ∧ z.val = x.val / 2^s.val := by
  refine ⟨_,Straight.shrBy x s h,(UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt h)),?_⟩
  change (x.bv >>> s.val).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem narrowed (wide : System.Platform.numBits = 64) (x : Std.U64) : (UScalar.cast .Usize x).val = x.val := by
  have : UScalarTy.Usize.numBits = 64 := wide
  rw [UScalar.cast_val_eq,this]; exact Nat.mod_eq_of_lt x.bv.isLt

theorem of_nodup {out : List Std.Usize} (h : (nats out).Nodup) : out.Nodup := List.Nodup.of_map _ h

set_option linter.unusedSimpArgs false in
/-- On one thread: either `None`, if the positions don't divide the items well, or the items in order. -/
theorem serial_ok (wide : System.Platform.numBits = 64) {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F}
    {below_ : T → T → Bool} {key : T → Std.U64} (keys : Keys ord fn f below_ key) (copy : core.marker.Copy T) (items : Slice T)
    (some_ : 0 < items.val.length) (few : items.val.length ≤ 2^32) :
    ∃ o, serial_ranges ord copy fn items f = ok o ∧ ∀ v, o = some v → Sorted below_ items.val v.val := by
  have max := SortDistribute.wide_size wide
  have fold := core.slice.iter.IteratorSliceIter.fold_eq
    (serial_ranges.closure.Insts.CoreOpsFunctionFnMutPairPairU64U64Shared2TPairU64U64 ord copy fn) f
    (fun p x => (core.cmp.impls.OrdU64.min p.1 (key x),core.cmp.impls.OrdU64.max p.2 (key x))) (fun p x => by
      change serial_ranges.closure.Insts.CoreOpsFunctionFnMutPairPairU64U64Shared2TPairU64U64.call_mut ord copy fn f ((p.1,p.2),x) = _
      simp only [serial_ranges.closure.Insts.CoreOpsFunctionFnMutPairPairU64U64Shared2TPairU64U64.call_mut]
      refine (Straight.pass (keys.reads x) _).trans ?_
      simp only [lift,bind_ok]) items 0 (core.num.U64.MAX,0#u64)
  have range := (SortSerial.folded key items.val (core.num.U64.MAX,0#u64)).2.2
  rw [List.drop_zero] at fold
  generalize items.val.foldl _ _ = ends at fold range
  obtain ⟨lo,hi⟩ := ends
  simp only at range
  by_cases ne : lo = hi
  · refine ⟨none,?_,fun v h => by simp at h⟩
    simp only [serial_ranges,core.slice.Slice.iter,bind_ok]
    refine (Straight.pass fold _).trans ?_
    simp only [uncurry,ne,ite_true]
  have order : lo.val ≤ hi.val := by
    have := range _ (List.getElem_mem some_); omega
  obtain ⟨i3,s1,s2,small,spread⟩ := SortSerial.shift_ok lo hi ne
  let shift := core.num.U32.saturating_sub i3 10#u32
  obtain ⟨base,b1,b2,bv⟩ := shifted lo shift small
  obtain ⟨top,t1,t2,tv⟩ := shifted hi shift small
  have under : lo.val / 2^shift.val ≤ hi.val / 2^shift.val := Nat.div_le_div_right order
  obtain ⟨i5,m1,m2,v5⟩ := Straight.minus64 top base (by rw [bv,tv]; exact under)
  have space : i5.val < 2^63 + 1024 := by
    rw [v5,bv,tv]
    have ht : hi.val < 2^64 := hi.bv.isLt
    rcases Nat.eq_zero_or_pos shift.val with z | p
    · have := spread z; rw [z]; omega
    · have : hi.val / 2^shift.val ≤ hi.val / 2 := Nat.div_le_div_left (by have := Nat.pow_le_pow_right (n := 2) (by omega) p; omega) (by omega)
      omega
  obtain ⟨i6,p1,p2,v6⟩ := Straight.plus64 i5 1#u64 (by scalar_tac)
  replace v6 : i6.val = i5.val + 1 := v6
  let buckets : Std.Usize := UScalar.cast .Usize i6
  have many : buckets.val = hi.val / 2^shift.val - lo.val / 2^shift.val + 1 := by
    simp only [buckets]; rw [narrowed wide,v6,v5,bv,tv]
  let g : T → Nat := slab key shift.val lo.val
  have inside : ∀ x ∈ items.val, g x < buckets.val := fun x m => by
    have := Nat.div_le_div_right (c := 2^shift.val) (range x m).2
    simp only [g,slab]; omega
  have found : ∀ x ∈ items.val, ∃ i : Std.Usize, serial_ranges.closure_1.Insts.CoreOpsFunctionFnTupleShared5TUsize.call ord copy fn (f,shift,base) x = ok i ∧
      i.val = g x := by
    intro x m
    obtain ⟨z,z1,z2,zv⟩ := shifted (key x) shift small
    obtain ⟨d,d1,d2,dv⟩ := Straight.minus64 z base (by rw [bv,zv]; exact Nat.div_le_div_right (range x m).1)
    refine ⟨UScalar.cast .Usize d,?_,by rw [narrowed wide,dv,bv,zv]; rfl⟩
    simp only [serial_ranges.closure_1.Insts.CoreOpsFunctionFnTupleShared5TUsize.call]
    refine (Straight.pass (keys.reads x) _).trans ?_
    simp only [z1,z2,lift,bind_ok,d1,d2]
  have : Nonempty Std.Usize := ⟨0#usize⟩
  choose! index finds indexed using found
  have gs : nats (items.val.map index) = items.val.map g := by
    rw [nats,List.map_map]; exact List.map_congr_left fun x m => indexed x m
  obtain ⟨zero,made,zv,zl⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize buckets rfl)
  replace zl : zero.val.length = buckets.val := zl
  have zeros (b : Nat) : (nats zero.slice.val).getD b 0 = 0 := by
    change (nats zero.val).getD b 0 = 0
    rw [zv]; simp only [nats,List.map_replicate,List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl
  have total (b : Nat) : (items.val.map g).count b ≤ items.val.length := by simpa using List.count_le_length (a := b) (l := items.val.map g)
  have within (c : Slice Std.Usize) (h : c.val.length = buckets.val) : ∀ id ∈ items.val.map index, id.val < c.val.length := by
    intro id m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    rw [h,indexed x mx]; exact inside x mx
  obtain ⟨out0,last0,walk0,_,len0,cells0⟩ := walk_exact (items.val.map index) zero.slice (within _ zl) (fun b => by
    rw [zeros,gs]; have := total b; omega)
  have count_run := SortSerial.counted (ord := ord) (copy := copy) (fn := fn) finds items.val 0 zero out0 last0 rfl walk0
  replace len0 : last0.val.length = buckets.val := len0.trans zl
  have cells : ∀ b (h : b < last0.val.length), (last0.val[b]).val = (items.val.map g).count b := by
    intro b h
    have := cells0 b (by change b < zero.val.length; omega)
    rw [zeros,gs] at this
    simpa [nats,List.getD_eq_getElem?_getD,h] using this
  have bucket_room : buckets.val < Std.Usize.max := by
    rw [max,many]; rw [v5,bv,tv] at space; omega
  obtain ⟨o,starts_run,cuts⟩ := SortSerial.starts_run (items.val.map g) last0 items.len (by simp) (by simp; omega) (by
    intro b m; obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m; rw [len0]; exact inside x mx) cells (by omega) buckets.val 0
    (alloc.vec.Vec.new Std.Usize) 0#usize (by omega) rfl (by simp [below])
  rw [len0] at cuts
  obtain ⟨one,q1,q2,_⟩ := Straight.plusSize last0.len 1#usize (show last0.val.length + 1 ≤ _ by omega)
  have asked : starts (alloc.vec.Vec.deref ⟨last0⟩) items.len = ok o := by
    rw [SortDistribute.deref_eq]
    simp only [starts,q1,q2,lift,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact starts_run
  -- Everything up to the starts.
  have front (rest : Option (alloc.vec.Vec T) → Prop) (done : ∃ r, (match o with
      | none => ok none
      | some val => do
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut (⟨last0⟩ : alloc.vec.Vec Std.Usize))
        let s2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) val { «end» := buckets }
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyUsize s1 s2
        let sorted ← bald_parallel_write.UninitVec.new T items.len
        let (slots, slots_mut_back) ← bald_parallel_write.UninitVec.slots_mut sorted
        let (next3, slots1) ← serial_ranges_loop1 ord copy fn ⟨items,0⟩ shift base f (deref_mut_back s3) slots
        let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.Usize) val { start := 1#usize }
        let b ← alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne alloc.alloc.Global core.cmp.PartialEqUsize next3 s4
        if b then ok none
        else do
          let sorted2 ← bald_parallel_write.UninitVec.assume_init (slots_mut_back slots1)
          let sorted3 ← serial_ranges_loop2 ord copy { start := 0#usize, «end» := buckets } val sorted2
          ok (some sorted3) : Result (Option (alloc.vec.Vec T))) = ok r ∧ rest r) : ∃ r, serial_ranges ord copy fn items f = ok r ∧ rest r := by
    obtain ⟨r,run,good⟩ := done
    refine ⟨r,?_,good⟩
    simp only [serial_ranges,core.slice.Slice.iter,bind_ok]
    refine (Straight.pass fold _).trans ?_
    simp only [uncurry,ne,ite_false,lift,bind_ok,s1,s2]
    simp only [show core.num.U32.saturating_sub i3 10#u32 = shift from rfl,b1,b2,t1,t2,m1,m2,p1,p2,lift,bind_ok,
      show UScalar.cast .Usize i6 = buckets from rfl,made,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    refine (Straight.pass count_run _).trans ?_
    refine (Straight.pass asked _).trans ?_
    cases o with
    | none => simpa [core.option.Try.branch,core.option.FromResidual.from_residual] using run
    | some val => simpa only [core.option.Try.branch,lift,bind_ok,uncurry] using run
  refine front _ ?_
  cases o with
  | none => exact ⟨none,rfl,fun v h => by simp at h⟩
  | some val =>
    have cut := cuts val rfl
    have vl : val.val.length = buckets.val + 1 := by simpa [nats] using congrArg List.length cut
    obtain ⟨first_,take_,fv,_⟩ := Straight.result (alloc.vec.Vec.index_RangeTo_spec val ⟨buckets⟩ (show buckets.val ≤ val.val.length by omega))
    have fv' : first_.val = val.val.take buckets.val := by rw [fv,List.slice,List.drop_zero,Nat.sub_zero]
    have fl : first_.val.length = buckets.val := by rw [fv',List.length_take]; omega
    obtain ⟨s3,copied,rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyUsize last0 first_
      (show last0.val.length = first_.val.length by omega))
    have cursors (b : Nat) (h : b < buckets.val) : (nats s3.val).getD b 0 = below (items.val.map g) b := by
      have : (nats val.val).getD b 0 = below (items.val.map g) b := by
        rw [cut]; simp [List.getD_eq_getElem?_getD,Nat.lt_succ_of_lt h]
      rw [← this,fv']
      simp [nats,List.getD_eq_getElem?_getD,List.getElem?_take,h]
    have beyond (b : Nat) (h : ¬ b < buckets.val) : (nats s3.val).getD b 0 = 0 := by
      have : (nats s3.val).length ≤ b := by simp only [nats,List.length_map]; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none this]
    obtain ⟨out,last,walked,ov,_,_⟩ := walk_exact (items.val.map index) s3 (within _ fl) (fun b => by
      rw [gs]
      by_cases h : b < buckets.val
      · rw [cursors b h,← below_succ]
        have : below (items.val.map g) (b+1) ≤ (items.val.map g).length := List.countP_le_length
        simp only [List.length_map] at this; omega
      · rw [beyond b h]; have := total b; omega)
    rw [gs] at ov
    have slots_ : nats out = (List.range items.val.length).map (slot (items.val.map g)) := by
      rw [ov,places_slot [] (items.val.map g) [] _ (by
        intro id m
        obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
        simpa using cursors _ (inside x mx))]
      simp
    have perm := slots_perm (items.val.map g)
    rw [List.length_map] at perm
    have once : out.Nodup := of_nodup (by rw [slots_]; exact perm.nodup_iff.mpr List.nodup_range)
    let blank : Slice (Option T) := .from (List.replicate items.len.val none) (by simp)
    have bl : blank.val.length = items.val.length := by simp [blank]
    obtain ⟨full,filled,fl2,ol,fits,_⟩ := SortSerial.placed (ord := ord) (copy := copy) (fn := fn) finds items.val 0 ⟨s3⟩ blank out last rfl walked once (by
      intro s m
      have : s.val ∈ (List.range items.val.length).map (slot (items.val.map g)) := by rw [← slots_]; exact List.mem_map.mpr ⟨s,m,rfl⟩
      rw [bl]; exact List.mem_range.mp (perm.mem_iff.mp this))
    obtain ⟨v,vl2,vh⟩ := SortedLists.placeable g items.val
    have whole : full.val = v.map some := by
      refine List.ext_getElem? fun s => ?_
      by_cases h : s < items.val.length
      · obtain ⟨k,hk,rfl⟩ := SortedLists.onto (xs := items.val.map g) (s := s) (by simpa using h)
        rw [List.length_map] at hk
        have at_ : (out[k]'(by omega)).val = slot (items.val.map g) k := by
          have := congrArg (fun l : List Nat => l[k]?) slots_
          simpa [nats,hk,ol] using this
        have := fits (out[k]'(by omega),items.val[k]) (by
          rw [List.mem_iff_getElem]; exact ⟨k,by simp only [List.length_zip]; omega,by simp only [List.getElem_zip]⟩)
        simp only [at_] at this
        rw [this,List.getElem?_map,vh k hk,List.getElem?_eq_getElem hk]; rfl
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]
    have ready : bald_parallel_write.UninitVec.assume_init full = ok (.from v (by rw [vl2]; exact items.property)) := by
      unfold bald_parallel_write.UninitVec.assume_init
      rw [ite_eq_left (by rw [whole]; simp)]
      congr 1
      refine congrArg alloc.vec.Vec.mk (Slice.ext _ _ ?_)
      simp [whole,List.filterMap_map]
    obtain ⟨tail_,drop_,_,_⟩ := Straight.result (alloc.vec.Vec.index_RangeFrom_spec val ⟨1#usize⟩ (show 1 ≤ val.val.length by omega))
    obtain ⟨differs,compared⟩ : ∃ b, alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne alloc.alloc.Global core.cmp.PartialEqUsize ⟨last⟩ tail_ = ok b := by
      unfold alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne
      split
      · exact SortSerial.ne_ok _ _
      · exact ⟨true,rfl⟩
    have good : SortedLists.Placed g items.val v := ⟨vl2,vh⟩
    have rangeOf (i : Nat) (h : i < buckets.val + 1) : (nats val.val).getD i 0 = below (v.map g) i := by
      rw [cut,SortedLists.below_perm good.perm]; simp [List.getD_eq_getElem?_getD,h]
    obtain ⟨sorted,new,run,sv,each_⟩ := SortSerial.sorts_run keys copy val buckets ((List.range buckets.val).map (SortedLists.bucket g v)) 0#usize
      (.from v (by rw [vl2]; exact items.property)) [] (by simp) (by omega) (by
        rw [SortedLists.buckets_join buckets.val v good.ordered fun x m => inside x (good.perm.mem_iff.mp m)]; simp) (by
        rw [rangeOf _ (by simp)]; simp [below]) (by
        intro i h
        have h' : i < buckets.val := by simpa using h
        simp only [show (0#usize).val = 0 from rfl,Nat.zero_add,List.getElem_map,List.getElem_range]
        rw [rangeOf _ (by omega),rangeOf _ (by omega),SortedLists.bucket_length])
    refine ⟨if differs then none else some sorted,?_,?_⟩
    · simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,take_,copied,bald_parallel_write.UninitVec.new,bald_parallel_write.UninitVec.slots_mut]
      refine (Straight.pass filled _).trans ?_
      simp only [bind_ok,uncurry,drop_,compared]
      cases differs with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true,ite_false,id]
        refine (Straight.pass ready _).trans ?_
        exact (Straight.pass run _).trans rfl
    · intro w h
      cases differs with
      | true => simp at h
      | false =>
        obtain rfl : sorted = w := by simpa using h
        have nl : new.length = buckets.val := by simpa using each_.length_eq.symm
        have listed : new = (List.range buckets.val).map fun b => (new[b]?).getD [] :=
          List.ext_getElem (by simp [nl]) fun b h _ => by simp [h]
        have joined := SortedLists.join_sorted (g := g) (after := fun a b => below_ b a = true) (v := v)
          (fun a b lt bad => absurd (slab_mono (shift := shift.val) (lo := lo.val) (keys.mono b a bad)) (by simp only [g] at lt; omega)) buckets.val
          (fun b => (new[b]?).getD []) (fun b h => by
            have := (List.forall₂_iff_get.mp each_).2 b (by simpa using h) (by omega)
            simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range] at this
            simp only [List.getElem?_eq_getElem (show b < new.length by omega),Option.getD_some]
            exact ⟨this.1,this.2.imp fun h => by simp [h]⟩)
          good.ordered fun x m => inside x (good.perm.mem_iff.mp m)
        rw [← listed] at joined
        rw [Sorted,sv,List.nil_append]
        exact ⟨joined.1.trans good.perm,joined.2.imp fun h => by simpa using h⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem direct_ok (wide : System.Platform.numBits = 64) : ∃ d, DIRECT = ok d ∧ d.val = 2^18 := by
  have bits : UScalarTy.Usize.numBits = 64 := wide
  have val : (⟨(1#usize : Std.Usize).bv <<< 18⟩ : Std.Usize).val = 2^18 := by
    change ((1#usize : Std.Usize).bv <<< 18).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change (1#usize : Std.Usize).val <<< 18 % 2^UScalarTy.Usize.numBits = _
    rw [bits]; rfl
  refine ⟨_,?_,val⟩
  unfold DIRECT
  first
    | exact Straight.shl 1#usize 18#i32 (by rw [bits]; decide)
    | (refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
       change (1#usize : Std.Usize).bv.shiftLeft ((IScalar.hcast .U32 18#i32).val % UScalarTy.Usize.numBits) = _
       rw [bits]; rfl)

/-- `sort_by_position` returns, whatever the number of threads and the way Rayon runs the work, and gives the items in order. -/
theorem sort_ok {σ : Type} [Foreign σ] (wide : System.Platform.numBits = 64) {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F}
    {below_ : T → T → Bool} {key : T → Std.U64} (keys : Keys ord fn f below_ key) (copy : core.marker.Copy T) (par : bald_par.Par)
    (items : alloc.vec.Vec T) (few : items.val.length ≤ 2^32) {threads : Std.Usize} (runs_ : rayon_core.current_num_threads = ok threads)
    (alive : 0 < threads.val) (sane : threads.val * 4 ≤ Std.Usize.max) :
    ∃ out, sort_by_position ord copy fn par items f = ok out ∧ Sorted below_ items.val out.val := by
  obtain ⟨d,dr,dv⟩ := direct_ok wide
  obtain ⟨_,s,plain,good⟩ := range_sorted keys par items.slice
  have simple : ∃ out, (do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut items)
      let s1 ← bald_par.Par.sort_unstable ord par s
      ok (deref_mut_back s1)) = ok out ∧ Sorted below_ items.val out.val :=
    ⟨⟨s⟩,by simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry]; exact (Straight.pass plain _).trans rfl,good⟩
  -- The part after the shortcuts for one thread.
  have later : ∃ out, (if alloc.vec.Vec.len items < d then (do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut items)
        let s1 ← bald_par.Par.sort_unstable ord par s
        ok (deref_mut_back s1))
      else if threads = 1#usize then (do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut items)
        let s1 ← bald_par.Par.sort_unstable ord par s
        ok (deref_mut_back s1))
      else distribute copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord) par (alloc.vec.Vec.deref items) f ()) = ok out ∧
        Sorted below_ items.val out.val := by
    split
    · exact simple
    · rename_i big
      split
      · exact simple
      · have : d.val ≤ items.val.length := by simpa using big
        rw [SortDistribute.deref_eq]
        exact SortDistribute.distribute_ok wide keys copy par items.slice (show 0 < items.val.length by omega) few runs_ alive sane
  unfold sort_by_position
  simp only [runs_,dr,bind_ok]
  split
  · rename_i many
    split
    · rw [SortDistribute.deref_eq]
      obtain ⟨yes,asked,sorted⟩ := SortSerial.sorted_ok keys items.slice
      simp only [asked,bind_ok]
      cases yes with
      | true => exact ⟨items,by simp,.refl _,sorted rfl⟩
      | false =>
        have : 4096 ≤ items.val.length := by simpa using many
        obtain ⟨o,run,ordered⟩ := serial_ok wide keys copy items.slice (show 0 < items.val.length by omega) few
        simp only [Bool.false_eq_true,ite_false,run,bind_ok]
        cases o with
        | some v => exact ⟨v,rfl,ordered v rfl⟩
        | none => rename_i one; simpa [one] using simple
    · rename_i more
      simpa only [more,ite_false] using later
  · exact later

/-! ### Pairs of numbers -/

/-- An order that compares pairs as Rust does. Each translation has its own, and all of this holds by definition. -/
structure Pairs (ord : core.cmp.Ord PairSort.Pair) : Prop where
  cmp : ∀ a b, ord.cmp a b = core.tuple.OrdPair.cmp core.cmp.OrdU64 core.cmp.OrdU64 a b
  part : ∀ a b, ord.partialOrdInst.partial_cmp a b = core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst a b
  lt : ∀ a b, ord.partialOrdInst.lt a b = ok (PairSort.below a b)

/-- The order of pairs, with the first number as the position. -/
theorem Pairs.keys {ord : core.cmp.Ord PairSort.Pair} (pairs : Pairs ord) {fn : core.ops.function.Fn F PairSort.Pair Std.U64} {f : F}
    (reads : ∀ x, fn.call f x = ok x.1) : Keys ord fn f PairSort.below (·.1) := by
  have cmp (a b : PairSort.Pair) : ord.cmp a b =
      ok (if a.1.val = b.1.val then compare a.2.val b.2.val else compare a.1.val b.1.val) := by
    have part (x y : Std.U64) : core.cmp.OrdU64.cmp x y = ok (compare x.val y.val) := rfl
    rw [pairs.cmp]
    simp only [core.tuple.OrdPair.cmp]
    rcases Nat.lt_trichotomy a.1.val b.1.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,Nat.ne_of_lt h]
    · simp [h]
    · simp [Nat.compare_eq_gt.mpr h,Nat.ne_of_gt h]
  have part (a b : PairSort.Pair) : ord.partialOrdInst.partial_cmp a b =
      ok (some (if a.1.val = b.1.val then compare a.2.val b.2.val else compare a.1.val b.1.val)) := by
    have one (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
    rw [pairs.part]
    simp only [core.tuple.PartialOrdPair.partial_cmp,liftFun2,one]
    rcases Nat.lt_trichotomy a.1.val b.1.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,Nat.ne_of_lt h]
    · simp [h]
    · simp [Nat.compare_eq_gt.mpr h,Nat.ne_of_gt h]
  refine ⟨⟨pairs.lt,PairSort.below_order⟩,fun xs => ⟨fun a _ b _ => ⟨_,cmp a b,?_⟩,
    fun a _ b _ => PairSort.below_order.1 a b,fun a _ b _ c _ => PairSort.below_order.2 a b c⟩,fun a b => ⟨_,part a b,?_⟩,reads,fun a b h => ?_⟩
  · unfold PairSort.below
    split <;> rw [Nat.compare_eq_lt,decide_eq_true_iff] <;> omega
  · unfold PairSort.below
    split <;> rw [Nat.compare_eq_gt,decide_eq_true_iff] <;> omega
  · simp only [PairSort.below,decide_eq_true_iff] at h
    omega

/-- The rows of `.eh_frame_hdr`, an address and the place of its record each: sorted by address. -/
theorem rows_sorted {σ : Type} [Foreign σ] (wide : System.Platform.numBits = 64) {ord : core.cmp.Ord PairSort.Pair} (pairs : Pairs ord) {fn : core.ops.function.Fn F PairSort.Pair Std.U64} {f : F}
    (reads : ∀ x, fn.call f x = ok x.1) (copy : core.marker.Copy PairSort.Pair) (par : bald_par.Par) (rows : alloc.vec.Vec PairSort.Pair)
    (few : rows.val.length ≤ 2^32) {threads : Std.Usize} (runs_ : rayon_core.current_num_threads = ok threads) (alive : 0 < threads.val)
    (sane : threads.val * 4 ≤ Std.Usize.max) :
    ∃ out, sort_by_position ord copy fn par rows f = ok out ∧
      out.val.Perm rows.val ∧ out.val.Pairwise fun a b => a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val ≤ b.2.val := by
  obtain ⟨out,run,perm,order⟩ := sort_ok wide (pairs.keys reads) copy par rows few runs_ alive sane
  refine ⟨out,run,perm,order.imp fun h => ?_⟩
  simp only [PairSort.below,decide_eq_false_iff_not] at h
  omega

/-! ### The hypotheses hold together -/

/-- Rust's order of pairs, as a translation defines it. -/
def pair_order : core.cmp.Ord PairSort.Pair where
  eqInst := ⟨⟨fun a b => ok (decide (a = b)),fun a b => ok (decide (a ≠ b))⟩,fun _ => ok ()⟩
  partialOrdInst := {
    partialEqInst := ⟨fun a b => ok (decide (a = b)),fun a b => ok (decide (a ≠ b))⟩
    partial_cmp := core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst
    lt := core.tuple.PartialOrdPair.lt core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst }
  cmp := core.tuple.OrdPair.cmp core.cmp.OrdU64 core.cmp.OrdU64

/-- The closure `|&(pc, _)| pc`. -/
def first_of : core.ops.function.Fn Unit PairSort.Pair Std.U64 := ⟨⟨⟨fun _ x => ok x.1⟩,fun f x => ok (x.1,f)⟩,fun _ x => ok x.1⟩

def rows : List PairSort.Pair := [(5#u64,1#u64),(2#u64,9#u64),(5#u64,0#u64)]

/-- Three rows, sorted by a machine with four threads. -/
theorem witness (wide : System.Platform.numBits = 64) (par : bald_par.Par) : letI : Foreign Unit := ⟨ok 4#usize⟩
    ∃ out, sort_by_position pair_order ⟨⟨ok,fun _ => ok⟩⟩ first_of par (.from rows (by simp [rows]; scalar_tac)) () = ok out ∧
      out.val = [(2#u64,9#u64),(5#u64,0#u64),(5#u64,1#u64)] := by
  let _ : Foreign Unit := ⟨ok 4#usize⟩
  obtain ⟨out,run,perm,order⟩ := rows_sorted wide (ord := pair_order) ⟨fun _ _ => rfl,fun _ _ => rfl,PairSort.pair_lt⟩ (fn := first_of) (f := ())
    (fun _ => rfl) ⟨⟨ok,fun _ => ok⟩⟩ par (.from rows (by simp [rows]; scalar_tac)) (by simp [rows]) (threads := 4#usize) rfl (by simp)
    (by have := SortDistribute.wide_size wide; simp; omega)
  refine ⟨out,run,(perm.trans ?_).eq_of_pairwise ?_ order ?_⟩
  · rw [alloc.vec.Vec.from_val]; decide
  · intro a b _ _ h k
    exact Prod.ext (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega))
  · decide

#print axioms witness
#print axioms rows_sorted
#print axioms sort_ok
end SortedItems
