import SortParallel

/-! `distribute` returns the sorted items, for any number of threads. -/
open Aeneas Aeneas.Std Result bald_bucket_sort bald_par SortParallel
namespace SortDistribute
variable {T F : Type}

theorem deref_eq {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := Slice.ext _ _ (by simp [alloc.vec.Vec.deref]; rfl)

theorem ceil_small (n : Nat) : 0 < UScalar.ceilPow2 n ∧ UScalar.ceilPow2 n ≤ 2*n + 1 := by
  unfold UScalar.ceilPow2
  split
  · omega
  · refine ⟨Nat.two_pow_pos _,?_⟩
    have := Nat.log2_self_le (show n-1 ≠ 0 by omega)
    rw [Nat.pow_succ]; omega

theorem wide_size (wide : System.Platform.numBits = 64) : Std.Usize.max = 2^64 - 1 := by
  have : Std.Usize.numBits = 64 := by rw [Std.Usize.numBits_def]; exact wide
  rw [Std.Usize.max_def,this]

set_option linter.unusedSimpArgs false in
/-- Items at their slots, then each range sorted. `run` is what `scatter` gave with the splitters. -/
theorem finish {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {below_ : T → T → Bool} {key : T → Std.U64}
    (keys : Keys ord fn f below_ key) (copy : core.marker.Copy T) (par : Par) {splitters_ : List Std.U64} {items : List T}
    (buckets n : Std.Usize) (count : splitters_.length < buckets.val) (room : n.val * 8 ≤ Std.Usize.max) {g : T → Nat} (gv : g = level splitters_ key)
    (sorted : alloc.vec.Vec T) (starts_ : alloc.vec.Vec Std.Usize) (placed : SortedLists.Placed g items sorted.val)
    (cuts : nats starts_.val = (List.range (buckets.val+1)).map (below (items.map g))) :
    ∃ out, (do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sorted)
      let s1 := alloc.vec.Vec.deref starts_
      let (ranges1, ranges_back) ← ranges s s1 buckets
      let i2 ← 8#usize * n
      let large ← i2 / buckets
      let (ii, into_iter_back) ← bald_par.Par.into_iter_mut (alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT (Slice T)) par ranges1
      let ii1 ← bald_par.ParIteratorExt.for_each_par.default (lends := lends_items (Slice T))
          (bald_par.ParIteratorExt.Blanket (rayon.vec.IntoIter.Insts.RayonIterParallelIterator (Slice T)))
          (distribute.closure_2.Insts.CoreOpsFunctionFnPairShared7ParMut4SliceTuple copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord))
          ii (large, ())
      let ranges2 := into_iter_back ii1
      let s2 := ranges_back ranges2
      ok (deref_mut_back s2)) = ok out ∧ Sorted below_ items out.val := by
  have all : ∀ x ∈ items, g x < buckets.val := fun x _ => by
    rw [gv]; exact Nat.lt_of_le_of_lt List.countP_le_length count
  obtain ⟨out,fin,cut,ov,fv⟩ := ranges_ok placed buckets all sorted.slice rfl starts_.slice cuts
  obtain ⟨i2,t1,t2,v2⟩ := Straight.timesSize 8#usize n (by rw [Nat.mul_comm] at room; exact room)
  obtain ⟨large,div_,_⟩ := Straight.result (Std.Usize.div_spec i2 (y := buckets) (by omega))
  obtain ⟨r,run,lens,good⟩ := sorted_ranges keys copy par buckets count gv placed out ov large
  refine ⟨⟨fin r.vec⟩,?_,by rw [show (⟨fin r.vec⟩ : alloc.vec.Vec T).val = (fin r.vec).val from rfl,fv _ lens]; exact good⟩
  simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,deref_eq]
  refine (Straight.pass cut _).trans ?_
  simp only [t1,t2,bind_ok,uncurry,div_]
  refine (Straight.pass (show bald_par.Par.into_iter_mut (alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT (Slice T)) par out =
    ok (⟨par,out⟩,rayon.vec.IntoIter.vec) by unfold bald_par.Par.into_iter_mut; exact Straight.pass rfl _) _).trans ?_
  refine (Straight.pass run _).trans ?_
  rfl

/-- The shift without a check. -/
theorem shr_wrap (wide : System.Platform.numBits = 64) (x : Std.Usize) : Std.Usize.wrapping_shr x (IScalar.hcast .U32 10#i32) = ⟨x.bv >>> 10⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have : UScalarTy.Usize.numBits = 64 := wide
  change x.bv.ushiftRight ((IScalar.hcast .U32 10#i32).val % UScalarTy.Usize.numBits) = x.bv.ushiftRight 10
  rw [this]; rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- `distribute` sorts, whatever the splitters are. -/
theorem distribute_ok {σ : Type} [Foreign σ] (wide : System.Platform.numBits = 64) {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64}
    {f : F} {below_ : T → T → Bool} {key : T → Std.U64} (keys : Keys ord fn f below_ key) (copy : core.marker.Copy T) (par : Par) (items : Slice T)
    (some_ : 0 < items.val.length) (few : items.val.length ≤ 2^32) {threads : Std.Usize} (runs_ : rayon_core.current_num_threads = ok threads)
    (alive : 0 < threads.val) (sane : threads.val * 4 ≤ Std.Usize.max) :
    ∃ out, distribute copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord) par items f () = ok out ∧ Sorted below_ items.val out.val := by
  have max := wide_size wide
  have shr : items.len >>> 10#i32 = ok ⟨items.len.bv >>> 10⟩ := Straight.shr items.len 10#i32 (by
    have : UScalarTy.Usize.numBits = 64 := wide
    rw [this]; decide)
  have down : (⟨items.len.bv >>> 10⟩ : Std.Usize).val = items.val.length / 1024 := by
    change (items.len.bv >>> 10).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have ceil := ceil_small (items.val.length / 1024)
  obtain ⟨buckets,pow,bv⟩ := Straight.result (UScalar.next_power_of_two.spec (⟨items.len.bv >>> 10⟩ : Std.Usize) (by
    rw [down]; have : UScalarTy.Usize.numBits = 64 := wide
    rw [this]; omega))
  rw [down] at bv
  have pos : 0 < buckets.val := by omega
  have cap : buckets.val ≤ 2^23 + 1 := by omega
  have room : buckets.val * 8 * items.val.length ≤ Std.Usize.max := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right 8 cap) few
    rw [max]; omega
  obtain ⟨split_,made,sl,order⟩ := splitters_ok keys.reads items buckets pos some_ room
  obtain ⟨one,m1,m2,ov⟩ := Straight.minusSize buckets 1#usize pos
  replace ov : one.val = buckets.val - 1 := ov
  have count : split_.val.length < buckets.val := by omega
  choose level_ finds lv using fun x : T => bucket_ok split_.slice order (key x)
  have under : ∀ x, (level_ x).val ≤ buckets.val - 1 := fun x => by rw [lv,← sl]; exact List.countP_le_length
  have scattered : ∃ (sorted : alloc.vec.Vec T) (starts_ : alloc.vec.Vec Std.Usize) (g : T → Nat), g = level split_.val key ∧
      SortedLists.Placed g items.val sorted.val ∧ nats starts_.val = (List.range (buckets.val+1)).map (below (items.val.map g)) ∧
      (one.val < 2^16 ∧ scatter copy U16.Insts.Bald_bucket_sortBucketId
          (distribute.closure.Insts.CoreOpsFunctionFnPairUsizeShared6TU16 copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord))
          par items buckets (split_,f) = ok (sorted,starts_) ∨
        ¬ one.val < 2^16 ∧ scatter copy Usize.Insts.Bald_bucket_sortBucketId
          (distribute.closure_1.Insts.CoreOpsFunctionFnPairUsizeShared6TUsize copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord))
          par items buckets (split_,f) = ok (sorted,starts_)) := by
    by_cases small : one.val < 2^16
    · obtain ⟨v,starts_,run,placed,cuts⟩ := SortScatter.scatter_ok (inst := U16.Insts.Bald_bucket_sortBucketId)
        (index := core.convert.num.FromUsizeU16.from) (fun b => rfl) copy
        (fn := distribute.closure.Insts.CoreOpsFunctionFnPairUsizeShared6TU16 copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord)) (f := (split_,f))
        (of := fun x => UScalar.cast .U16 (level_ x)) par items (fun i x _ => by
          change distribute.closure.Insts.CoreOpsFunctionFnPairUsizeShared6TU16.call copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord) (split_,f) (i,x) = _
          change (do let i ← fn.call f x; let i1 ← bucket_of (alloc.vec.Vec.deref split_) i; ok (UScalar.cast .U16 i1)) = _
          refine (Straight.pass (keys.reads x) _).trans ?_
          rw [deref_eq]
          exact Straight.pass (finds x) _) buckets (by omega) (fun x _ => by
          have := under x
          simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.cast_val_eq]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)) runs_ alive sane
      refine ⟨v,starts_,_,?_,placed,cuts,.inl ⟨small,run⟩⟩
      funext x
      have := under x
      simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt (by change _ < 2^16; omega),lv]; rfl
    · obtain ⟨v,starts_,run,placed,cuts⟩ := SortScatter.scatter_ok (inst := Usize.Insts.Bald_bucket_sortBucketId) (index := fun b => b) (fun b => rfl) copy
        (fn := distribute.closure_1.Insts.CoreOpsFunctionFnPairUsizeShared6TUsize copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord)) (f := (split_,f))
        (of := level_) par items (fun i x _ => by
          change distribute.closure_1.Insts.CoreOpsFunctionFnPairUsizeShared6TUsize.call copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord) (split_,f) (i,x) = _
          change (do let i ← fn.call f x; bucket_of (alloc.vec.Vec.deref split_) i) = _
          refine (Straight.pass (keys.reads x) _).trans ?_
          rw [deref_eq]
          exact finds x) buckets (by omega) (fun x _ => by have := under x; omega) runs_ alive sane
      exact ⟨v,starts_,_,funext lv,placed,cuts,.inr ⟨small,run⟩⟩
  obtain ⟨sorted,starts_,g,gv,placed,cuts,run⟩ := scattered
  obtain ⟨out,rest,good⟩ := finish keys copy par buckets items.len count (by simp; omega) gv sorted starts_ placed cuts
  obtain ⟨_,e1,e2,_⟩ := Straight.timesSize 8#usize items.len (by simp; omega)
  refine ⟨out,?_,good⟩
  unfold distribute
  first
    | refine (Straight.pass shr _).trans ?_
    | refine (Straight.pass (congrArg ok (shr_wrap wide items.len)) _).trans ?_
  refine (Straight.pass (show core.num.Usize.next_power_of_two _ = ok buckets from pow) _).trans ?_
  refine (Straight.pass made _).trans ?_
  simp only [m1,m2,lift,bind_ok,U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from]
  rcases run with ⟨small,run⟩ | ⟨big,run⟩
  · rw [dite_eq_left small]
    simp only [core.result.Result.is_ok,bind_ok,ite_true]
    refine (Straight.pass run _).trans ?_
    simpa only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,e1,e2] using rest
  · rw [dite_eq_right big]
    simp only [core.result.Result.is_ok,bind_ok,Bool.false_eq_true,ite_false]
    refine (Straight.pass run _).trans ?_
    simpa only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,e1,e2] using rest

#print axioms distribute_ok
end SortDistribute
