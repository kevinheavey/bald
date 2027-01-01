import MergeShardStarts
import MergeDeduped
import MergeResultStarts
import MergeStartsEnds

/-! That `dedup_named` returns, for the result words that its shards store. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- A parallel map over a range returns if each of its calls does. -/
theorem range_collects {F R : Type} (fn : core.ops.function.Fn F Std.Usize R) (f : F) (par : bald_par.Par) (n : Std.Usize)
    (call : ∀ i : Std.Usize, i.val < n.val → Returns (fn.call f i)) :
    Returns (rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator
        (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger) fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨⟨par,⟨0#usize,n⟩⟩,f⟩) := by
  have items : ParLaws.Gives (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger)
      (⟨par,⟨0#usize,n⟩⟩ : rayon.range.Iter Std.Usize) (rayon.range.IterUsize.items ⟨0#usize,n⟩) := ⟨_,rfl,ParLaws.of_all _ _⟩
  have size : (rayon.range.IterUsize.items ⟨0#usize,n⟩).length = n.val := by simp [rayon.range.IterUsize.items]
  obtain ⟨ys,ran,all⟩ := ParLaws.each_ok (fn.call f) (fun _ _ => True) (rayon.range.IterUsize.items ⟨0#usize,n⟩) (fun x mem => by
    obtain ⟨y,run⟩ := call x (by
      simp only [rayon.range.IterUsize.items,List.mem_ofFn] at mem
      obtain ⟨k,rfl⟩ := mem
      have := k.isLt
      simp at this ⊢
      omega)
    exact ⟨y,run,trivial⟩)
  obtain ⟨v,made,_⟩ := ParLaws.collect_ok (ParLaws.gives_map fn f items ran) (by rw [← all.length_eq,size]; scalar_tac)
  exact ⟨v,made⟩

theorem enumerate_collects {T F R : Type} (fn : core.ops.function.Fn F (Std.Usize × T) R) (f : F) (par : bald_par.Par) (s : Slice T)
    (call : ∀ (i : Std.Usize) (x : T), s.val[i.val]? = some x → Returns (fn.call f (i,x))) :
    Returns (rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator
        (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT T)) fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨⟨⟨par,s⟩⟩,f⟩) := by
  obtain ⟨out,numbered,items,places⟩ := ParLaws.numbered_ok s.val 0 (by have := s.property; omega)
  have size : out.length = s.val.length := by rw [← items]; simp
  obtain ⟨ys,ran,all⟩ := ParLaws.each_ok (fn.call f) (fun _ _ => True) out (fun p mem => by
    obtain ⟨j,lt,is⟩ := List.getElem_of_mem mem
    have one := congrArg (·[j]?) places
    have two := congrArg (·[j]?) items
    simp only [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,is] at one two
    rw [List.getElem?_range' (by rw [← size]; exact lt)] at one
    obtain ⟨y,run⟩ := call p.1 p.2 (by rw [show p.1.val = j by simpa using one]; exact two.symm)
    exact ⟨y,run,trivial⟩)
  obtain ⟨v,made,_⟩ := ParLaws.collect_ok (ParLaws.gives_map fn f (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT T)
    (ParLaws.gives_iter par s) numbered) ran) (by rw [← all.length_eq,size]; exact s.property)
  exact ⟨v,made⟩

theorem max_returns (s : Slice Std.U64) :
    Returns (core.iter.traits.iterator.Iterator.max.default (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.U64) core.marker.CopyU64)
      core.cmp.OrdU64 ⟨⟨s,0⟩⟩) := by
  refine Returns.of (p := fun _ => True) ?_
  unfold core.iter.traits.iterator.Iterator.max.default core.iter.traits.iterator.Iterator.fold.default
  refine Ends.loops (fun x => x.1.it.slice = s) (fun x => x.1.it.slice.val.length - x.1.it.i) ?_ rfl
  rintro ⟨⟨⟨s',i⟩⟩,best,u⟩ rfl
  dsimp only [core.iter.traits.iterator.IteratorCopied,core.iter.adapters.copied.IteratorCopied.next,core.iter.traits.iterator.IteratorSliceIter]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i lt
    simp only [bind_ok]
    refine Ends.take rfl ?_
    refine Ends.step (mid := fun _ => True) ?_ fun r _ => Ends.ret ⟨rfl,by dsimp only; simp at lt; omega⟩
    have step : Returns (core.iter.traits.iterator.Iterator.max.default.step core.cmp.OrdU64 best s'[i]) := by
      unfold core.iter.traits.iterator.Iterator.max.default.step
      cases best with
      | none => exact ⟨_,rfl⟩
      | some b => simp only [core.cmp.OrdU64,core.cmp.impls.OrdU64.cmp,bind_ok]; exact ⟨_,rfl⟩
    obtain ⟨a,run⟩ := step
    exact Ends.take run (Ends.ret trivial)
  · simp only [bind_ok]
    exact Ends.take rfl (Ends.ret trivial)

theorem sum_returns (s : Slice Std.Usize) (fits : (s.val.map (·.val)).sum ≤ Std.Usize.max) : ∃ n : Std.Usize,
    (core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.iter.traits.accum.checked.SumSharedUsize ⟨s,0⟩ = ok n ∧
      core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.iter.traits.accum.wrapping.SumSharedUsize ⟨s,0⟩ = ok n) ∧
    n.val = (s.val.map (·.val)).sum := by
  have yields := Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice s 0
  rw [List.drop_zero] at yields
  obtain ⟨r,one,two,value⟩ := yields.sumUsize fits
  exact ⟨r,⟨one,two⟩,value⟩

/-- The expansion of one table, from the words that its shards store. -/
theorem results_expand {SHARDS OFFSETS : Std.Usize} (storage) {sec : ScanSec OFFSETS} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (wide : OFFSETS.val = SHARDS.val + 1) (placed : ∀ f ∈ st, g f < SHARDS.val) (results : Slice Std.U32) (all : results.val.length = st.length) :
    Returns (expand_results storage sec results (Array.repeat SHARDS 0#u32)) := by
  unfold expand_results
  obtain ⟨n,run,wraps,sum⟩ := Straight.plusSize SHARDS 1#usize (by have := OFFSETS.hBounds; have : (1#usize : Std.Usize).val = 1 := rfl; scalar_tac)
  refine Returns.of (p := fun _ => True) (Ends.take (x := n) (by first | exact run | exact congrArg ok wraps) (Ends.take (m := massert _) (Straight.holds _ (UScalar.eq_of_val_eq (by rw [wide,sum]; rfl))) ?_))
  refine (expand_ends _ storage sec st g good results _ all fun o t at_ ⟨f,mem,shard⟩ => ?_).imp fun _ _ => trivial
  have lt := placed f mem
  show Returns (expand_results.closure.Insts.CoreOpsFunctionFnPairOrderedFragShared2U32MergeFrag.call SHARDS OFFSETS (Array.repeat SHARDS 0#u32) (o,t))
  unfold expand_results.closure.Insts.CoreOpsFunctionFnPairOrderedFragShared2U32MergeFrag.call
  show Returns (rebased o t (Array.repeat SHARDS 0#u32))
  unfold rebased
  simp only [result_owned,lift,bind_ok]
  obtain ⟨b,read⟩ := read_array (v := Array.repeat SHARDS 0#u32) (i := o.shard) (by simp [Array.repeat]; omega)
  have is := at_array b read
  have zero : b = 0#u32 := by
    have := List.mem_of_getElem? is
    simp only [Array.repeat,Array.from_val] at this
    exact (List.mem_replicate.mp this).2
  subst zero
  obtain ⟨z,run,_⟩ := Straight.plus32 (t &&& ~~~2147483648#u32) 0#u32 (by
    have zero : (0#u32 : Std.U32).val = 0 := rfl
    rw [zero,Nat.add_zero]
    generalize (t &&& ~~~2147483648#u32) = w
    scalar_tac)
  first
    | exact Returns.of (p := fun _ => True) (Ends.take read (Ends.take run (Ends.ret trivial)))
    | exact Returns.of (p := fun _ => True) (Ends.take read (Ends.ret trivial))

theorem exact_expands {SHARDS OFFSETS : Std.Usize} (storage) {sec : ScanSec OFFSETS} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (results : Slice ExactResult) (all : results.val.length = st.length) :
    Returns (expand_table P.Insts.CoreOpsFunctionFnPairOrderedFragShared0ExactResultMergeFrag storage sec results exact_fragment) := by
  refine Returns.of (expand_ends _ storage sec st g good results _ all fun o t at_ _ => ?_)
  show Returns (exact_fragment o t)
  unfold exact_fragment ExactResult.fragment core.sync.atomic.AtomicU64Align8U64.load
  simp only [lift,bind_ok,Straight.shr t.1 32#i32 ⟨by decide,by decide⟩]
  exact ⟨_,rfl⟩

/-- Every capacity that `dedup_named` asks for is at most half of the fragments. -/
theorem caps_end {SHARDS OFFSETS : Std.Usize} (some_ : 2 ≤ SHARDS.val) (most : SHARDS.val ≤ 32) (heavy long many : Bool) (bytes : Std.U64) (fragments : Std.Usize)
    (room : fragments.val * 96 < 2^64) (rows : Slice Std.Usize) (each : ∀ c ∈ rows.val, c.val ≤ fragments.val) :
    Ends (core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
        (dedup_named.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeUsize SHARDS OFFSETS)) (core.iter.traits.collect.FromIteratorVec Std.Usize)
      ⟨⟨rows,0⟩,(heavy,long,many,bytes,fragments)⟩) fun v => v.val.length = rows.val.length ∧ ∀ c ∈ v.val, 2 * c.val ≤ fragments.val := by
  refine slice_collects rows _ _ fun c mem => ?_
  have le := each c mem
  show ∃ y, dedup_named.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeUsize.call_mut SHARDS OFFSETS (heavy,long,many,bytes,fragments) c = _ ∧ _
  have times (k : Std.Usize) (small : k.val ≤ 10) (pos : 0 < k.val) : ∃ d : Std.Usize, k * SHARDS = ok d ∧ Std.Usize.wrapping_mul k SHARDS = d ∧ d.val = k.val * SHARDS.val := by
    have : k.val * SHARDS.val ≤ 10 * 32 := Nat.mul_le_mul small most
    obtain ⟨d,run,wraps,is⟩ := Straight.timesSize k SHARDS (by scalar_tac)
    exact ⟨d,run,wraps,is⟩
  have over (a d : Std.Usize) (pos : 0 < d.val) : ∃ q : Std.Usize, a / d = ok q ∧ q.val = a.val / d.val := Straight.result (Std.Usize.div_spec a (y := d) (by omega))
  have three : (Usize.saturating_mul c 3#usize).val ≤ 3 * c.val := by
    show (UScalar.saturating_mul c 3#usize).val ≤ _
    rw [UScalar.saturating_mul_val_eq]
    exact (Nat.min_le_right _ _).trans (by rw [Nat.mul_comm]; exact le_refl _)
  obtain ⟨d4,run4,wraps4,is4⟩ := times 4#usize (by decide) (by decide)
  obtain ⟨d10,run10,wraps10,is10⟩ := times 10#usize (by decide) (by decide)
  obtain ⟨d2,run2,wraps2,is2⟩ := times 2#usize (by decide) (by decide)
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have ten : (10#usize : Std.Usize).val = 10 := rfl
  have two : (2#usize : Std.Usize).val = 2 := rfl
  rw [four] at is4; rw [ten] at is10; rw [two] at is2
  obtain ⟨q4,div4,to4⟩ := over (Usize.saturating_mul c 3#usize) d4 (by omega)
  obtain ⟨q10,div10,to10⟩ := over (Usize.saturating_mul c 3#usize) d10 (by omega)
  obtain ⟨q2,div2,to2⟩ := over c d2 (by omega)
  have half4 : 2 * q4.val ≤ fragments.val := by
    have := Nat.div_le_div_left (c := 8) (a := (Usize.saturating_mul c 3#usize).val) (b := d4.val) (by omega) (by decide)
    omega
  have half10 : 2 * q10.val ≤ fragments.val := by
    have := Nat.div_le_div_left (c := 20) (a := (Usize.saturating_mul c 3#usize).val) (b := d10.val) (by omega) (by decide)
    omega
  have half2 : 2 * q2.val ≤ fragments.val := by
    have := Nat.div_le_div_left (c := 4) (a := c.val) (b := d2.val) (by omega) (by decide)
    omega
  obtain ⟨p,product,wraps,_⟩ := Straight.times64 (UScalar.cast .U64 fragments) 80#u64 (by
    have : (UScalar.cast .U64 fragments : Std.U64).val ≤ fragments.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    have eighty : (80#u64 : Std.U64).val = 80 := rfl
    scalar_tac)
  unfold dedup_named.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeUsize.call_mut
  suffices Ends _ fun r : Std.Usize × dedup_named.closure SHARDS OFFSETS => r.2 = (heavy,long,many,bytes,fragments) ∧ 2 * r.1.val ≤ fragments.val by
    obtain ⟨⟨y,same⟩,run,rfl,half⟩ := this
    exact ⟨y,run,half⟩
  cases heavy
  · cases long
    · cases many
      · exact Ends.take (m := lift _) rfl (Ends.take (x := d10) (by first | exact run10 | exact congrArg ok wraps10) (Ends.take div10 (Ends.ret ⟨rfl,half10⟩)))
      · refine Ends.take (m := lift _) rfl (Ends.take (x := p) (by first | exact product | exact congrArg ok wraps) ?_)
        split
        · exact Ends.take (x := d2) (by first | exact run2 | exact congrArg ok wraps2) (Ends.take div2 (Ends.ret ⟨rfl,half2⟩))
        · exact Ends.take (m := lift _) rfl (Ends.take (x := d10) (by first | exact run10 | exact congrArg ok wraps10) (Ends.take div10 (Ends.ret ⟨rfl,half10⟩)))
    · exact Ends.take (m := lift _) rfl (Ends.take (x := d10) (by first | exact run10 | exact congrArg ok wraps10) (Ends.take div10 (Ends.ret ⟨rfl,half10⟩)))
  · exact Ends.take (m := lift _) rfl (Ends.take (x := d4) (by first | exact run4 | exact congrArg ok wraps4) (Ends.take div4 (Ends.ret ⟨rfl,half4⟩)))

/-- For any words there is a run whose result words end up with them. -/
theorem words_end (cut : Nat → bald_par.Cut) (child : Nat → bald_par.Par) (w : Slice Std.U32) (total : Std.Usize) (size : w.val.length = total.val) :
    ∃ v, hashed_words (.mk cut (fun k => ((w.val[k]?).getD 0#u32).val) child) total = ok v ∧ v.deref = cells w := by
  refine ⟨⟨cells w⟩,?_,Slice.ext _ _ (by rw [read_vec]; rfl)⟩
  unfold hashed_words bald_par.vec
  rw [dite_eq_left (by simp; scalar_tac)]
  refine congrArg ok (alloc.vec.Vec.ext _ _ ?_)
  rw [alloc.vec.Vec.from_val]
  refine Eq.trans ?_ (cells_val w).symm
  refine List.ext_getElem (by simp [size]) fun k one two => ?_
  have lt : k < w.val.length := by simpa using two
  simp only [List.getElem_map,List.getElem_range]
  have same : ∀ x : Std.U32, x = w.val[k] → (x,(fun _ => x : Std.U32 → Std.U32)) = (w.val[k],fun _ => w.val[k]) := by rintro x rfl; rfl
  refine same _ (UScalar.eq_of_val_eq ?_)
  have top := (w.val[k]).hBounds
  simp only [bald_par.Par.pick,List.getElem?_eq_getElem lt,Option.getD_some]
  exact Nat.mod_eq_of_lt top

theorem exact_words_end (cut : Nat → bald_par.Cut) (child : Nat → bald_par.Par) (w : Slice Std.U64) (total : Std.Usize) (size : w.val.length = total.val) :
    ∃ v, exact_words (.mk cut (fun k => ((w.val[k]?).getD 0#u64).val) child) total = ok v ∧ v.deref = cells w := by
  refine ⟨⟨cells w⟩,?_,Slice.ext _ _ (by rw [read_vec]; rfl)⟩
  unfold exact_words bald_par.vec
  rw [dite_eq_left (by simp; scalar_tac)]
  refine congrArg ok (alloc.vec.Vec.ext _ _ ?_)
  rw [alloc.vec.Vec.from_val]
  refine Eq.trans ?_ (cells_val w).symm
  refine List.ext_getElem (by simp [size]) fun k one two => ?_
  have lt : k < w.val.length := by simpa using two
  simp only [List.getElem_map,List.getElem_range]
  have same : ∀ x : Std.U64, x = w.val[k] → (x,(fun _ => x : Std.U64 → Std.U64)) = (w.val[k],fun _ => w.val[k]) := by rintro x rfl; rfl
  refine same _ (UScalar.eq_of_val_eq ?_)
  have top := (w.val[k]).hBounds
  simp only [bald_par.Par.pick,List.getElem?_eq_getElem lt,Option.getD_some]
  exact Nat.mod_eq_of_lt top

theorem no_words (par : bald_par.Par) : (∃ v, hashed_words par 0#usize = ok v) ∧ ∃ v, exact_words par 0#usize = ok v := by
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  constructor
  · unfold hashed_words bald_par.vec
    exact ⟨_,dite_eq_left (by simp [zero])⟩
  · unfold exact_words bald_par.vec
    exact ⟨_,dite_eq_left (by simp [zero])⟩

theorem policy_returns : ∃ p, bald_performance_policy.merge.PRODUCTION = ok p := by
  suffices Ends bald_performance_policy.merge.PRODUCTION fun _ => True from Returns.of this
  have wide : 20 < UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]
  have at20 : (0 : Int) ≤ (20#i32 : Std.I32).val ∧ (20#i32 : Std.I32).toNat < UScalarTy.U64.numBits := ⟨by decide,by decide⟩
  have at30 : (0 : Int) ≤ (30#i32 : Std.I32).val ∧ (30#i32 : Std.I32).toNat < UScalarTy.U64.numBits := ⟨by decide,by decide⟩
  have size20 : (0 : Int) ≤ (20#i32 : Std.I32).val ∧ (20#i32 : Std.I32).toNat < UScalarTy.Usize.numBits := ⟨by decide,wide⟩
  unfold bald_performance_policy.merge.PRODUCTION
  exact Ends.take (Straight.shl _ _ at20) (Ends.take (Straight.shl _ _ at20) (Ends.take (Straight.shl _ _ size20) (Ends.take (Straight.shl _ _ size20)
    (Ends.take (Straight.shl _ _ at20) (Ends.take (Straight.shl _ _ at30) (Ends.ret trivial))))))

theorem range_returns_vec {α : Type} {v : alloc.vec.Vec α} {a b : Std.Usize} (up : a.val ≤ b.val) (inside : b.val ≤ v.val.length) :
    ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v { start := a, «end» := b } = ok w ∧ w.val.length = b.val - a.val := by
  have run : Returns (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v { start := a, «end» := b }) := by
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index]
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      exact (no ⟨up,inside⟩).elim
  obtain ⟨w,run⟩ := run
  exact ⟨w,run,by rw [range_window w run]; simp; omega⟩

/-- The table of one section, on the route with hashes. -/
theorem hashed_call {SHARDS OFFSETS : Std.Usize} (wide : OFFSETS.val = SHARDS.val + 1) (deferred : alloc.vec.Vec Bool) (results starts storage) (scans : alloc.vec.Vec (ScanSec OFFSETS))
    (j : Std.Usize) (id : MergeInputId) {late : Bool} {a b : Std.Usize} {sec : ScanSec OFFSETS} {st : List FragStage} {g : FragStage → Nat} (marked : deferred.val[j.val]? = some late)
    (first : starts.val[j.val]? = some a) (next : starts.val[j.val+1]? = some b) (up : a.val ≤ b.val) (inside : b.val ≤ results.val.length)
    (at_ : scans.val[place id]? = some sec) (good : GoodScan sec st g) (placed : ∀ f ∈ st, g f < SHARDS.val) (all : b.val - a.val = st.length) :
    Returns (dedup_named.closure_5.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call SHARDS OFFSETS (deferred,results,starts,storage,scans) (j,id)) := by
  suffices Ends _ fun _ => True from Returns.of this
  unfold dedup_named.closure_5.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call
  refine Ends.take (vec_index marked) ?_
  cases late with
  | true => exact ⟨_,rfl,trivial⟩
  | false =>
    obtain ⟨k,plus,wraps,sum⟩ := Straight.plusSize j 1#usize (by
      have := (List.getElem?_eq_some_iff.mp next).1; have := starts.property; have : (1#usize : Std.Usize).val = 1 := rfl; omega)
    obtain ⟨w,window_,size⟩ := range_returns_vec (v := results) up inside
    obtain ⟨p,place_,is⟩ := index_place id
    obtain ⟨t,made⟩ := results_expand storage good wide placed w (size.trans all)
    exact Ends.take (vec_index first) (Ends.take (x := k) (by first | exact plus | exact congrArg ok wraps) (Ends.take (vec_index (by rw [sum]; exact next)) (Ends.take window_ (Ends.take place_ (Ends.take (vec_index (by rw [is]; exact at_)) ⟨t,made,trivial⟩)))))

/-- The table of one section, on the route that compares bytes. -/
theorem exact_call {SHARDS OFFSETS : Std.Usize} (exact : alloc.vec.Vec ExactResult) (starts storage) (scans : alloc.vec.Vec (ScanSec OFFSETS))
    (j : Std.Usize) (id : MergeInputId) {a b : Std.Usize} {sec : ScanSec OFFSETS} {st : List FragStage} {g : FragStage → Nat}
    (first : starts.val[j.val]? = some a) (next : starts.val[j.val+1]? = some b) (up : a.val ≤ b.val) (inside : b.val ≤ exact.val.length)
    (at_ : scans.val[place id]? = some sec) (good : GoodScan sec st g) (all : b.val - a.val = st.length) :
    Returns (dedup_named.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call SHARDS OFFSETS (exact,starts,storage,scans) (j,id)) := by
  suffices Ends _ fun _ => True from Returns.of this
  unfold dedup_named.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call
  obtain ⟨k,plus,wraps,sum⟩ := Straight.plusSize j 1#usize (by
    have := (List.getElem?_eq_some_iff.mp next).1; have := starts.property; have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  obtain ⟨w,window_,size⟩ := range_returns_vec (v := exact) up inside
  obtain ⟨p,place_,is⟩ := index_place id
  obtain ⟨t,made⟩ := exact_expands (SHARDS := SHARDS) storage good w (size.trans all)
  exact Ends.take (vec_index first) (Ends.take (x := k) (by first | exact plus | exact congrArg ok wraps) (Ends.take (vec_index (by rw [sum]; exact next)) (Ends.take window_ (Ends.take place_ (Ends.take (vec_index (by rw [is]; exact at_)) ⟨t,made,trivial⟩)))))

/-- The shards and the tables return, so the whole step does. -/
theorem named_returns {SHARDS OFFSETS : Std.Usize} (hashable : Hashable (σ := σ)) (cut : Nat → bald_par.Cut) (child : Nat → bald_par.Par) (storage : bald_input_storage.LinkStorage)
    (scans : DedupScans OFFSETS) (names : MergeNames) (g : FragStage → Nat) (wide : OFFSETS.val = SHARDS.val + 1) (some_ : 2 ≤ SHARDS.val) (most_shards : SHARDS.val ≤ 32)
    (placed : ∀ f, g f < SHARDS.val) (small : scans.representatives.val.length + 1 < 2^32)
    (fixed : ∀ (i : Nat) (r r' : MergeInputId), scans.representatives.val[i]? = some r → scans.representatives.val[place r]? = some r' → place r' = place r)
    (back : ∀ (i : Nat) (r : MergeInputId), scans.representatives.val[i]? = some r → place r ≤ i)
    (fit : ∀ tables owners, Numbered scans.representatives.val scans.representatives.val.length tables owners → NamesFit scans names g owners)
    (estimated : ∀ es, scans.estimates = some es → ∀ e ∈ es.val, SHARDS.val ≤ e.2.val.length) (room : (names.representative_frags_by_name.val.map (·.val)).sum * 96 < 2^64)
    (counts : names.representative_frags_by_name.val.length = names.names.val.length) (allocs : names.name_alloc.val.length = names.names.val.length)
    (bytes_ : names.merge_data.val.length = names.sec_align.val.length) :
    ∃ pick, Returns (dedup_named SHARDS (.mk cut pick child) storage scans names) := by
  obtain ⟨⟨table_of,owners⟩,numbers_,numbered⟩ := number_tables_sound scans.representatives.deref (by rw [read_vec]; omega) (by rw [read_vec]; exact fixed) (by rw [read_vec]; exact back)
  rw [read_vec] at numbered
  dsimp only at numbered
  have fits := fit _ _ numbered
  obtain ⟨fragments,fragments_,total⟩ := sum_returns names.representative_frags_by_name.deref (by rw [read_vec]; exact fits.fits)
  rw [read_vec] at total
  obtain ⟨best,best_⟩ := max_returns names.name_align.deref
  have most_ := slice_max _ best best_
  rw [read_vec,show best.getD 1#u64 = core.option.Option.unwrap_or best 1#u64 by cases best <;> rfl] at most_
  obtain ⟨ok_,counted,bounded⟩ := countable_sound fragments names.representative_bytes (core.option.Option.unwrap_or best 1#u64)
  obtain ⟨n,plus,wraps,sum⟩ := Straight.plusSize SHARDS 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; have := OFFSETS.hBounds; scalar_tac)
  have offsets : massert (OFFSETS = n) = ok () := Straight.holds _ (UScalar.eq_of_val_eq (by rw [wide,sum]; rfl))
  cases ok_ with
  | false =>
    refine ⟨fun _ => 0,Returns.of (p := fun _ => True) ?_⟩
    unfold dedup_named
    refine Ends.take (x := n) (by first | exact plus | exact congrArg ok wraps) (Ends.take offsets (Ends.take numbers_ (Ends.take rfl (Ends.take (x := fragments) (by first | exact fragments_.1 | exact fragments_.2) (Ends.take rfl (Ends.take rfl (Ends.take best_ (Ends.take rfl (Ends.take counted ?_)))))))))
    exact Ends.take rfl (Ends.take rfl (Ends.ret trivial))
  | true =>
    have bounded := bounded rfl
    obtain ⟨policy,policy_⟩ := policy_returns
    have few : owners.val.length ≤ scans.representatives.val.length := numbered.few
    have sized := bounded.few
    have wide32 : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    have here : ∀ id ∈ owners.val, ∃ sec st, scans.sections.val[place id]? = some sec ∧ GoodScan sec st g := by
      intro id mem
      obtain ⟨sec,st,_,_,_,at_,good,_⟩ := fits.each id mem
      exact ⟨sec,st,at_,good⟩
    have records := fits.records
    -- Where the results of each table start.
    obtain ⟨starts,starts_,made⟩ := result_starts_sound owners.deref scans.sections.deref (by
      intro id mem
      rw [read_vec] at mem ⊢
      obtain ⟨sec,_,at_,_⟩ := here id mem
      exact (List.getElem?_eq_some_iff.mp at_).1) (by rw [read_vec]; omega) (by simp only [read_vec]; omega)
    simp only [read_vec] at made
    let i := inputsOf scans names owners starts
    have within : Within i g (bytesIn names.merge_data.deref) fragments.val names.representative_bytes.val (core.option.Option.unwrap_or best 1#u64).val := by
      refine ⟨bounded,fun id mem => ?_,?_,?_⟩
      · simp only [i,inputsOf,read_vec] at mem ⊢
        obtain ⟨sec,st,align,ni,top,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := fits.each id mem
        exact ⟨sec,st,align,h1,h2,h3,h4,h5,h6,h10.trans (most_ top (List.mem_of_getElem? h9))⟩
      · simp only [i,inputsOf,read_vec]; omega
      · simp only [i,inputsOf,read_vec]; exact fits.spans
    have starts' : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) i.starts.val := by simp only [i,inputsOf,read_vec]; exact made
    have named : ∀ id ∈ i.tables.val, ∃ ni, i.names.val[place id]? = some ni ∧ ni.val < names.names.val.length := by
      intro id mem
      simp only [i,inputsOf,read_vec] at mem ⊢
      obtain ⟨sec,st,align,ni,top,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := fits.each id mem
      exact ⟨ni,h7,h8⟩
    have known : ∀ id ∈ i.tables.val, place id < names.merge_data.deref.val.length := by
      intro id mem
      simp only [i,inputsOf,read_vec] at mem ⊢
      obtain ⟨sec,st,align,ni,top,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := fits.each id mem
      rw [bytes_]
      exact (List.getElem?_eq_some_iff.mp h5).1
    -- The number of all results.
    let slots := owners.val.map (slotsOf scans.sections.val)
    have width : i.tables.val.length = owners.val.length := by simp only [i,inputsOf,read_vec]
    have last_at : starts.val.length - 1 < starts.val.length := by rw [made.1]; omega
    let total_ := starts.val[starts.val.length - 1]
    have all_ : total_.val = slots.sum := by
      have := made.2 (starts.val.length - 1) total_ (List.getElem?_eq_getElem last_at)
      rw [this,made.1,Nat.add_sub_cancel,List.take_of_length_le (by simp)]
    have last_ : core.slice.Slice.last starts.deref = ok (some total_) := by
      have : starts.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      simp [core.slice.Slice.last,alloc.vec.Vec.deref,List.getLast?_eq_some_getLast this,List.getLast_eq_getElem,total_]
    -- The places of one table.
    have table (j : Std.Usize) (id : MergeInputId) (at_ : owners.val[j.val]? = some id) : ∃ (sec : ScanSec OFFSETS) (st : List FragStage) (a b : Std.Usize), scans.sections.val[place id]? = some sec ∧
        GoodScan sec st g ∧ starts.val[j.val]? = some a ∧ starts.val[j.val+1]? = some b ∧ a.val ≤ b.val ∧ b.val ≤ slots.sum ∧ b.val - a.val = st.length := by
      obtain ⟨sec,st,sec_,good⟩ := here id (List.mem_of_getElem? at_)
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have long : starts.val.length = owners.val.length + 1 := by rw [made.1,List.length_map]
      have ha : starts.val[j.val]? = some starts.val[j.val] := List.getElem?_eq_getElem (by omega)
      have hb : starts.val[j.val+1]? = some starts.val[j.val+1] := List.getElem?_eq_getElem (by omega)
      have va := made.2 _ _ ha
      have vb := made.2 _ _ hb
      have one : (owners.val.map (slotsOf scans.sections.val))[j.val]? = some st.length := by
        rw [List.getElem?_map,at_]
        simp only [Option.map_some,slotsOf,sec_,Option.getD_some,good.records]
      rw [take_sum one] at vb
      have := take_total (owners.val.map (slotsOf scans.sections.val)) (j.val+1)
      rw [take_sum one] at this
      refine ⟨sec,st,_,_,sec_,good,ha,hb,?_,?_,?_⟩
      · rw [va,vb]; exact Nat.le_add_right _ _
      · rw [vb]; exact this
      · rw [va,vb]; exact Nat.add_sub_cancel_left _ _
    have nn : (alloc.vec.Vec.len names.names).val = names.names.val.length := by simp
    have sketches (sh : Std.Usize) (lt : sh.val < SHARDS.val) : Ends (shard_estimates owners.deref scans.sections.deref names.sec_ni.deref (alloc.vec.Vec.len names.names) sh)
        fun v => v.val.length = (alloc.vec.Vec.len names.names).val := by
      refine sketches_end _ _ _ _ sh (fun id mem => by rw [nn]; exact named id mem) fun id mem sec is => ?_
      rw [read_vec] at mem
      obtain ⟨s,st,at_,good⟩ := here id mem
      obtain ⟨a,b,ha,hb,sum_,inside⟩ := good.runs sh.val (by omega)
      exact Returns.of (shard_part_ends _ sec sh (by rw [is,read_vec]; exact at_) ha hb (by omega) inside)
    -- What the steps before the shards decide.
    obtain ⟨heavy,heavy_⟩ : ∃ h : Bool, (if fragments ≥ 65536#usize then (do
        let i4 ← lift (UScalar.cast .U64 fragments)
        let i5 ← i4 * 96#u64
        ok (decide (names.representative_bytes ≥ i5))) else ok false) = ok h ∧ (if fragments ≥ 65536#usize then (do
        let i4 ← lift (UScalar.cast .U64 fragments)
        let i5 ← lift (Std.U64.wrapping_mul i4 96#u64)
        ok (decide (names.representative_bytes ≥ i5))) else ok false) = ok h := by
      obtain ⟨p,product,wraps',_⟩ := Straight.times64 (UScalar.cast .U64 fragments) 96#u64 (by
        have : (UScalar.cast .U64 fragments : Std.U64).val ≤ fragments.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
        have six : (96#u64 : Std.U64).val = 96 := rfl
        have : fragments.val * 96 < 2^64 := by rw [total]; exact room
        scalar_tac)
      split
      · exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass product _).trans rfl),(Straight.pass rfl _).trans ((Straight.pass (x := p) (congrArg ok wraps') _).trans rfl)⟩
      · exact ⟨_,rfl,rfl⟩
    obtain ⟨skip,skip_⟩ : ∃ h : Bool,
        (if heavy = true then
          if scans.hashed2 = true then ok (decide (SHARDS = SMALL_MERGE_SHARDS)) else ok true
        else ok false) = ok h := by
      split
      · split <;> exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    obtain ⟨long,long_⟩ : ∃ l, bald_performance_policy.merge.MergePolicy.long_compare policy fragments skip = ok l := by
      unfold bald_performance_policy.merge.MergePolicy.long_compare
      split <;> exact ⟨_,rfl⟩
    obtain ⟨compact,compact_⟩ : ∃ c, (if long = true then bald_performance_policy.merge.MergePolicy.compact_radix policy fragments else ok false) = ok c := by split <;> exact ⟨_,rfl⟩
    obtain ⟨caps,caps_,caps_len,caps_small⟩ := caps_end (OFFSETS := OFFSETS) some_ most_shards heavy long (decide (fragments ≥ 65536#usize)) names.representative_bytes fragments (by rw [total]; exact room)
      names.representative_frags_by_name.deref (fun c mem => by
        rw [read_vec] at mem
        rw [total]
        exact List.single_le_sum (by simp) _ (List.mem_map_of_mem mem))
    rw [read_vec] at caps_len
    have ready (sh : Std.Usize) (lt : sh.val < SHARDS.val) (estimate : Bool) := shard_starts (SHARDS := SHARDS) caps scans.estimates estimate names.names fragments owners scans.sections names.sec_ni
      (alloc.vec.Vec.len names.names) (decide (fragments ≥ 65536#usize)) starts names.sec_align names.merge_data scans.hashed2 sh bounded (fun c mem => .inl (caps_small c mem))
      (caps_len.trans (counts.trans nn.symm)) nn.symm (fun es is e mem => lt.trans_le (estimated es is e mem)) (sketches sh lt)
    have fit_len : (alloc.vec.Vec.len names.names).val ≤ Std.Usize.max := by scalar_tac
    let E : Slice Std.U64 := Slice.from (List.replicate (alloc.vec.Vec.len names.names).val 0#u64) (by rw [List.length_replicate]; exact fit_len)
    let A : Slice Std.U64 := Slice.from (List.replicate (alloc.vec.Vec.len names.names).val 1#u64) (by rw [List.length_replicate]; exact fit_len)
    cases long with
    | true =>
      obtain ⟨estimate,estimate_⟩ : ∃ e, (do
          let bulky ← bald_performance_policy.merge.MergePolicy.estimate_cardinality policy fragments
          if bulky then ok true
          else if compact then
            if SHARDS = LARGE_MERGE_SHARDS then ok (core.option.Option.is_some scans.estimates)
            else ok false
          else ok false) = ok e := by
        obtain ⟨b,h⟩ : ∃ b, bald_performance_policy.merge.MergePolicy.estimate_cardinality policy fragments = ok b := ⟨_,rfl⟩
        rw [h,bind_ok]
        split
        · exact ⟨_,rfl⟩
        · split
          · split <;> exact ⟨_,rfl⟩
          · exact ⟨_,rfl⟩
      -- What each shard starts with.
      have each (k : Nat) : ∃ m : HashedMerge, ∀ sh : Std.Usize, sh.val = k → k < SHARDS.val → m.tables.val.length = (alloc.vec.Vec.len names.names).val ∧ (∀ t ∈ m.tables.val, Open t fragments.val) ∧ (∀ v, m.writes = some v → v.val.length = (alloc.vec.Vec.len names.names).val) ∧
          ∀ words exact, Returns (merge_shard HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge sh i E A { m with data := names.merge_data.deref, results := words.deref, hashed2 := scans.hashed2 }) →
            Returns (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call SHARDS OFFSETS
              (caps,true,scans.estimates,estimate,names.names,fragments,owners,scans.sections,names.sec_ni,alloc.vec.Vec.len names.names,decide (fragments ≥ 65536#usize),starts,names.sec_align,names.merge_data,words,scans.hashed2,exact) sh) := by
        by_cases lt : k < SHARDS.val
        · obtain ⟨sh,is⟩ : ∃ sh : Std.Usize, sh.val = k := ⟨Usize.ofNatCore k (by have := SHARDS.hBounds; scalar_tac),by simp⟩
          obtain ⟨ends,als,ends_,als_,⟨m,h1,h2,h3,h4⟩,_⟩ := ready sh (by omega) estimate
          obtain rfl : ends = E := Slice.ext _ _ (by rw [ends_]; simp [E])
          obtain rfl : als = A := Slice.ext _ _ (by rw [als_]; simp [A])
          exact ⟨m,fun sh' is' _ => by
            obtain rfl : sh' = sh := UScalar.eq_of_val_eq (is'.trans is.symm)
            exact ⟨h1,h2,h3,h4⟩⟩
        · exact ⟨⟨alloc.vec.Vec.new _,names.merge_data.deref,Slice.from [] (by simp),none,true⟩,fun _ _ lt' => absurd lt' lt⟩
      choose m each using each
      obtain ⟨w,w_len,run⟩ := hashed_shards_end hashable (hashed2 := scans.hashed2) (names := (alloc.vec.Vec.len names.names).val) within wide (by rw [nn]; exact named) known starts' E A (by simp [E]) (by simp [A]) m
        (fun sh lt => by
          obtain ⟨h1,h2,h3,_⟩ := each sh (Usize.ofNatCore sh (by have := SHARDS.hBounds; scalar_tac)) (by simp) lt
          exact ⟨h1,h2,h3⟩)
      have w_len : w.val.length = total_.val := by rw [w_len,all_]; simp only [i,inputsOf,read_vec]; rfl
      obtain ⟨v,v_,v_is⟩ := words_end cut child w total_ w_len
      refine ⟨fun k => ((w.val[k]?).getD 0#u32).val,Returns.of (p := fun _ => True) ?_⟩
      revert v_
      generalize bald_par.Par.mk cut _ child = par
      intro v_
      obtain ⟨⟨n32,n32_⟩,n64,n64_⟩ := no_words par
      have v_len : v.val.length = slots.sum := by rw [← read_vec v,v_is,cells_val,List.length_map,w_len,all_]
      obtain ⟨shards,shards_⟩ := range_collects (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup SHARDS OFFSETS)
        (caps,true,scans.estimates,estimate,names.names,fragments,owners,scans.sections,names.sec_ni,alloc.vec.Vec.len names.names,decide (fragments ≥ 65536#usize),starts,names.sec_align,names.merge_data,v,scans.hashed2,n64)
        par SHARDS (fun sh lt => by
          obtain ⟨_,_,_,go⟩ := each sh.val sh rfl lt
          exact go _ _ (by rw [v_is]; exact run sh lt))
      unfold dedup_named
      refine Ends.take (x := n) (by first | exact plus | exact congrArg ok wraps) (Ends.take offsets (Ends.take numbers_ (Ends.take rfl (Ends.take (x := fragments) (by first | exact fragments_.1 | exact fragments_.2) (Ends.take rfl (Ends.take rfl (Ends.take best_ (Ends.take rfl (Ends.take counted ?_)))))))))
      refine Ends.take (x := heavy) (by first | exact heavy_.1 | exact heavy_.2) (Ends.take skip_ (Ends.take policy_ (Ends.take long_ (Ends.take compact_ (Ends.take estimate_ (Ends.take rfl (Ends.take rfl (Ends.take caps_ ?_))))))))
      refine Ends.take starts_ (Ends.take last_ (Ends.take (x := total_) rfl ?_))
      refine Ends.take (x := total_) rfl (Ends.take v_ (Ends.take (x := 0#usize) rfl (Ends.take n64_ ?_)))
      refine Ends.take (x := ⟨par,⟨0#usize,SHARDS⟩⟩) rfl (Ends.take rfl (Ends.take shards_ ?_))
      -- The check of the sizes.
      obtain ⟨⟨big,rest⟩,any_⟩ := slice_any shards.deref (dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool SHARDS OFFSETS) () (fun x _ => by
        obtain ⟨⟨b,j⟩,inner⟩ := slice_any x.sizes.deref (dedup_named.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared3U64Bool SHARDS OFFSETS) () (fun y _ => by
          refine ⟨decide (y > core.convert.num.FromU64U32.from 2147483648#u32),?_⟩
          show dedup_named.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared3U64Bool.call_mut SHARDS OFFSETS () y = _
          unfold dedup_named.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared3U64Bool.call_mut
          exact (Straight.pass result_owned _).trans ((Straight.pass (x := core.convert.num.FromU64U32.from 2147483648#u32) rfl _).trans rfl))
        refine ⟨b,?_⟩
        show dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool.call_mut SHARDS OFFSETS () x = _
        unfold dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool.call_mut
        exact (Straight.pass rfl _).trans ((Straight.pass inner _).trans rfl))
      refine Ends.take rfl (Ends.take any_ ?_)
      cases big with
      | true => exact Ends.take rfl (Ends.take rfl (Ends.ret trivial))
      | false =>
        obtain ⟨out,out_,out_is⟩ := ((Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofVec v).map
          P.Insts.CoreOpsFunctionFnMutTupleAtomicU32Align4U32U32 core.sync.atomic.AtomicU32Align4U32.into_inner (fun w => w.1) (fun w _ => by
            simp [P.Insts.CoreOpsFunctionFnMutTupleAtomicU32Align4U32U32,P.Insts.CoreOpsFunctionFnMutTupleAtomicU32Align4U32U32.call_mut,core.sync.atomic.AtomicU32Align4U32.into_inner])).collect
            (by rw [List.length_map]; exact v.slice.property)
        have out_len : out.val.length = slots.sum := by rw [out_is,List.length_map,v_len]
        obtain ⟨late,late_,late_len,_⟩ := slice_collects owners.deref (dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool SHARDS OFFSETS) (names.name_alloc,names.sec_ni)
          (P := fun _ => True) (fun id mem => by
            rw [read_vec] at mem
            obtain ⟨_,_,_,ni,_,_,_,_,_,_,_,at_,lt,_⟩ := fits.each id mem
            obtain ⟨p,place_,is⟩ := index_place id
            have kept : names.name_alloc.val[(UScalar.cast .Usize ni : Std.Usize).val]? = some names.name_alloc.val[ni.val] := by
              rw [show (UScalar.cast .Usize ni : Std.Usize).val = ni.val from small_size ni]
              exact List.getElem?_eq_getElem (by rw [allocs]; exact lt)
            refine ⟨decide ¬(names.name_alloc.val[ni.val] = true),?_,trivial⟩
            show dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool.call_mut SHARDS OFFSETS (names.name_alloc,names.sec_ni) id = _
            unfold dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool.call_mut
            exact (Straight.pass place_ _).trans ((Straight.pass (vec_index (by rw [is]; exact at_)) _).trans ((Straight.pass (x := UScalar.cast .Usize ni) rfl _).trans
              ((Straight.pass (vec_index kept) _).trans rfl))))
        rw [read_vec] at late_len
        obtain ⟨made_,made__⟩ := enumerate_collects (dedup_named.closure_5.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag SHARDS OFFSETS)
          (late,out,starts,storage,scans.sections) par owners.slice (fun j id at_ => by
            have at_ : owners.val[j.val]? = some id := at_
            obtain ⟨sec,st,a,b,h1,h2,h3,h4,h5,h6,h7⟩ := table j id at_
            have lt := (List.getElem?_eq_some_iff.mp at_).1
            exact hashed_call wide late out starts storage scans.sections j id (List.getElem?_eq_getElem (by rw [late_len]; exact lt)) h3 h4 h5 (by rw [out_len]; exact h6) h1 h2 (fun f _ => placed f) h7)
        refine Ends.take rfl (Ends.take rfl (Ends.take out_ (Ends.take rfl (Ends.take rfl (Ends.take late_ ?_)))))
        exact Ends.take rfl (Ends.take rfl (Ends.take rfl (Ends.take made__ (Ends.ret trivial))))
    | false =>
      -- What each shard starts with.
      have each (k : Nat) : ∃ m : ExactMerge, ∀ sh : Std.Usize, sh.val = k → k < SHARDS.val → m.tables.val.length = (alloc.vec.Vec.len names.names).val ∧ (∀ v, m.writes = some v → v.val.length = (alloc.vec.Vec.len names.names).val) ∧
          ∀ words exact, Returns (merge_shard ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge sh i E A { m with data := names.merge_data.deref, results := exact.deref }) →
            Returns (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup.call SHARDS OFFSETS
              (caps,false,scans.estimates,false,names.names,fragments,owners,scans.sections,names.sec_ni,alloc.vec.Vec.len names.names,decide (fragments ≥ 65536#usize),starts,names.sec_align,names.merge_data,words,scans.hashed2,exact) sh) := by
        by_cases lt : k < SHARDS.val
        · obtain ⟨sh,is⟩ : ∃ sh : Std.Usize, sh.val = k := ⟨Usize.ofNatCore k (by have := SHARDS.hBounds; scalar_tac),by simp⟩
          obtain ⟨ends,als,ends_,als_,_,⟨m,h1,h3,h4⟩⟩ := ready sh (by omega) false
          obtain rfl : ends = E := Slice.ext _ _ (by rw [ends_]; simp [E])
          obtain rfl : als = A := Slice.ext _ _ (by rw [als_]; simp [A])
          exact ⟨m,fun sh' is' _ => by
            obtain rfl : sh' = sh := UScalar.eq_of_val_eq (is'.trans is.symm)
            exact ⟨h1,h3,h4⟩⟩
        · exact ⟨⟨alloc.vec.Vec.new _,names.merge_data.deref,Slice.from [] (by simp),none⟩,fun _ _ lt' => absurd lt' lt⟩
      choose m each using each
      obtain ⟨w,w_len,run⟩ := exact_shards_end (names := (alloc.vec.Vec.len names.names).val) within wide (by rw [nn]; exact named) known starts' E A (by simp [E]) (by simp [A]) m
        (fun sh lt => by
          obtain ⟨h1,h3,_⟩ := each sh (Usize.ofNatCore sh (by have := SHARDS.hBounds; scalar_tac)) (by simp) lt
          exact ⟨h1,h3⟩)
      have w_len : w.val.length = total_.val := by rw [w_len,all_]; simp only [i,inputsOf,read_vec]; rfl
      obtain ⟨v,v_,v_is⟩ := exact_words_end cut child w total_ w_len
      refine ⟨fun k => ((w.val[k]?).getD 0#u64).val,Returns.of (p := fun _ => True) ?_⟩
      revert v_
      generalize bald_par.Par.mk cut _ child = par
      intro v_
      obtain ⟨⟨n32,n32_⟩,n64,n64_⟩ := no_words par
      have v_len : v.val.length = slots.sum := by rw [← read_vec v,v_is,cells_val,List.length_map,w_len,all_]
      obtain ⟨shards,shards_⟩ := range_collects (dedup_named.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShardDedup SHARDS OFFSETS)
        (caps,false,scans.estimates,false,names.names,fragments,owners,scans.sections,names.sec_ni,alloc.vec.Vec.len names.names,decide (fragments ≥ 65536#usize),starts,names.sec_align,names.merge_data,n32,scans.hashed2,v)
        par SHARDS (fun sh lt => by
          obtain ⟨_,_,go⟩ := each sh.val sh rfl lt
          exact go _ _ (by rw [v_is]; exact run sh lt))
      unfold dedup_named
      refine Ends.take (x := n) (by first | exact plus | exact congrArg ok wraps) (Ends.take offsets (Ends.take numbers_ (Ends.take rfl (Ends.take (x := fragments) (by first | exact fragments_.1 | exact fragments_.2) (Ends.take rfl (Ends.take rfl (Ends.take best_ (Ends.take rfl (Ends.take counted ?_)))))))))
      refine Ends.take (x := heavy) (by first | exact heavy_.1 | exact heavy_.2) (Ends.take skip_ (Ends.take policy_ (Ends.take long_ (Ends.take compact_ (Ends.take (x := false) rfl (Ends.take rfl (Ends.take rfl (Ends.take caps_ ?_))))))))
      refine Ends.take starts_ (Ends.take last_ (Ends.take (x := total_) rfl ?_))
      refine Ends.take (x := 0#usize) rfl (Ends.take n32_ (Ends.take (x := total_) rfl (Ends.take v_ ?_)))
      refine Ends.take (x := ⟨par,⟨0#usize,SHARDS⟩⟩) rfl (Ends.take rfl (Ends.take shards_ ?_))
      obtain ⟨made_,made__⟩ := enumerate_collects (dedup_named.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag SHARDS OFFSETS)
        (v,starts,storage,scans.sections) par owners.slice (fun j id at_ => by
          have at_ : owners.val[j.val]? = some id := at_
          obtain ⟨sec,st,a,b,h1,h2,h3,h4,h5,h6,h7⟩ := table j id at_
          exact exact_call (SHARDS := SHARDS) v starts storage scans.sections j id h3 h4 h5 (by rw [v_len]; exact h6) h1 h2 h7)
      obtain ⟨late,late_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len owners) rfl)
      exact Ends.take rfl (Ends.take rfl (Ends.take rfl (Ends.take made__ (Ends.take rfl (Ends.take late_ (Ends.ret trivial))))))

#print axioms named_returns
#print axioms range_collects
#print axioms enumerate_collects
#print axioms max_returns
#print axioms sum_returns
end bald_layout_bin_merge_dedup
