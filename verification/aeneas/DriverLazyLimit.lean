import ResolveLazyTable
import YieldLoop

/-! The capacity test only decides whether to walk the shards. The walk
reads each occupied row, including aliases, without consulting ordinals.
The hashbrown interface gives each shard its capacity, iteration order and
a per-hash sequence of candidates drawn from that very order. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table bald_resolve_lazy_shard
open core.iter.traits.iterator core.iter.traits.accum
namespace DriverLazyLimit
set_option maxHeartbeats 3000000

abbrev Shard := hashbrown_1.table.HashTable LazyEntry allocator_api2.stable.alloc.global.Global
abbrev width (e : LazyEntry) := UScalar.cast .Usize e.name_len

theorem widened (e : LazyEntry) : (width e).val = e.name_len.val := by
  rw [width,UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  change e.name_len.val < 2^System.Platform.numBits
  have bound : e.name_len.val < 2^32 := e.name_len.bv.isLt
  rcases System.Platform.numBits_eq with eq|eq <;> rw [eq] <;> omega

def peak : List Std.Usize → Nat
  | [] => 0
  | x :: xs => max x.val (peak xs)

theorem below {x : Std.Usize} {xs : List Std.Usize} (mem : x ∈ xs) : x.val ≤ peak xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [peak]
    rcases List.mem_cons.mp mem with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private def best (o : Option Std.Usize) := (o.getD 0#usize).val

private theorem walk {I : Type} {it : Iterator I Std.Usize} {i : I} {xs : List Std.Usize}
    (run : it.Yields i xs)
    (f : core.ops.function.FnMut Unit (Option Std.Usize × Std.Usize) (Option Std.Usize))
    (step : ∀ b x, ∃ a, f.call_mut () (b,x) = ok (a,()) ∧ best a = max (best b) x.val)
    (b : Option Std.Usize) :
    ∃ a, Iterator.fold.default it f i b () = ok a ∧ best a = max (best b) (peak xs) := by
  unfold Iterator.fold.default
  induction run generalizing b with
  | nil stop =>
    refine ⟨b,?_,by simp [peak]⟩
    rw [loop.eq_def]
    simp [stop]
  | @cons _ _ x xs next _ ih =>
    obtain ⟨a,call,eq⟩ := step b x
    obtain ⟨r,rest,val⟩ := ih a
    refine ⟨r,?_,by rw [val,eq,max_assoc,peak]⟩
    rw [loop.eq_def]
    simp [next,call,rest]

theorem maximum {I : Type} {it : Iterator I Std.Usize} {i : I} {xs : List Std.Usize}
    (run : it.Yields i xs) :
    ∃ r, Iterator.max.default it core.cmp.OrdUsize i = ok r ∧ best r = peak xs := by
  unfold Iterator.max.default
  suffices ∀ f : core.ops.function.FnMut Unit (Option Std.Usize × Std.Usize) (Option Std.Usize),
      (∀ b x, f.call_mut () (b,x) = (do
        let a ← Iterator.max.default.step core.cmp.OrdUsize b x
        ok (a,()))) → ∃ r, Iterator.fold.default it f i none () = ok r ∧ best r = peak xs from
    this _ (fun _ _ => rfl)
  intro f call
  have next : ∀ b x, ∃ a, f.call_mut () (b,x) = ok (a,()) ∧ best a = max (best b) x.val := by
    intro b x
    rw [call]
    cases b with
    | none => exact ⟨some x,by simp [Iterator.max.default.step],by simp [best]⟩
    | some y =>
      refine ⟨some (if compare y.val x.val = .gt then y else x),by simp [Iterator.max.default.step,core.cmp.impls.OrdUsize.cmp],?_⟩
      split
      · rename_i h
        exact (max_eq_left (Nat.le_of_lt (Nat.compare_eq_gt.mp h))).symm
      · rename_i h
        exact (max_eq_right (Nat.le_of_not_gt (mt Nat.compare_eq_gt.mpr h))).symm
  obtain ⟨r,h,eq⟩ := walk run f next none
  exact ⟨r,h,by simpa [best] using eq⟩

abbrev rowsFn := LazyTable.batch_name_limit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1HashTableLazyEntryGlobalIter2LazyEntry
abbrev lengthsFn := LazyTable.batch_name_limit.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1LazyEntryUsize
abbrev capacityFn := LazyTable.batch_name_limit.closure.Insts.CoreOpsFunctionFnMutTupleShared1HashTableLazyEntryGlobalUsize
abbrev rowsIt := hashbrown_1.table.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT LazyEntry
abbrev intoRows := core.iter.traits.collect.IntoIterator.Blanket rowsIt
abbrev lengthsIt := IteratorMap (IteratorFlatMap (IteratorSliceIter Shard) intoRows rowsFn) lengthsFn
abbrev capsIt := IteratorMap (IteratorSliceIter Shard) capacityFn

def widths (ss : List Shard) := ((ss.map fun s => s.2.1).flatten).map width
def capacity (ss : List Shard) := ((ss.map Prod.fst).map UScalar.val).sum

private theorem iterated (xs : List LazyEntry) : rowsIt.Yields xs xs := by
  induction xs with
  | nil => exact .nil rfl
  | cons _ _ ih => exact .cons rfl ih

theorem scanned (s : Slice Shard) :
    lengthsIt.Yields ⟨⟨some ⟨s,0⟩,(),none⟩,()⟩ (widths s.val) := by
  have sliced : (IteratorSliceIter Shard).Yields ⟨s,0⟩ s.val := Iterator.Yields.ofSlice s 0
  obtain ⟨lists,all,run⟩ := YieldLoop.flatMap (fn := rowsFn) (into := intoRows)
    (fun sh xs => xs = sh.2.1) () sliced fun sh _ => ⟨sh.2.1,sh.2.1,sh.2.1,by
      simp [LazyTable.batch_name_limit.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1HashTableLazyEntryGlobalIter2LazyEntry.call_mut,
        hashbrown_1.table.HashTable.iter],rfl,iterated _,rfl⟩
  have eq : lists = s.val.map (fun sh => sh.2.1) := by
    clear run
    generalize s.val = ss at all ⊢
    induction all with
    | nil => rfl
    | cons e _ ih => simp [e,ih]
  rw [eq] at run
  exact run.map lengthsFn () width (fun _ _ => by
    simp [LazyTable.batch_name_limit.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1LazyEntryUsize.call_mut,lift,width])

theorem counted (s : Slice Shard) :
    capsIt.Yields ⟨⟨s,0⟩,()⟩ (s.val.map Prod.fst) := by
  exact (Iterator.Yields.ofSlice s 0).map capacityFn () Prod.fst (fun _ _ => by
    simp [LazyTable.batch_name_limit.closure.Insts.CoreOpsFunctionFnMutTupleShared1HashTableLazyEntryGlobalUsize.call_mut,
      hashbrown_1.table.HashTable.capacity])

private theorem tooLarge {I : Type} {it : Iterator I Std.Usize} {i : I} {xs : List Std.Usize}
    (run : it.Yields i xs) (a : Std.Usize)
    (over : Std.Usize.max < a.val + (xs.map UScalar.val).sum) :
    integerSum a (fun x y => x + y) it i = fail .integerOverflow := by
  unfold integerSum
  induction run generalizing a with
  | nil stop =>
    simp at over
    scalar_tac
  | @cons _ _ x xs step _ ih =>
    simp only [List.map_cons,List.sum_cons] at over
    rw [loop.eq_def]
    by_cases fit : a.val + x.val ≤ UScalar.max .Usize
    · obtain ⟨y,add,eq⟩ := Straight.result (UScalar.add_spec (x := a) (y := x) fit)
      have more : Std.Usize.max < y.val + (xs.map UScalar.val).sum := by omega
      simp [sumStep,step,add,ih y more]
    · have no : ¬ UScalar.check_bounds .Usize (a.val + x.val) := by
        intro h
        apply fit
        have lt := UScalar.check_bounds_imp_inBounds h
        unfold UScalar.inBounds at lt
        rw [UScalar.max_USize_eq]
        simpa only [Std.Usize.max,Std.Usize.numBits,UScalarTy.Usize_numBits_eq] using Nat.le_sub_one_of_lt lt
      have bad : a + x = fail .integerOverflow := by
        change UScalar.tryMk _ _ = _
        rw [UScalar.tryMk,UScalar.tryMkOpt,dite_eq_right no]
        rfl
      simp [sumStep,step,bad]

/-- No assumption that adding the reported capacities always fits.
The checked addition fails on overflow. The unchecked addition keeps
the low bits, so the scan can still run. -/
theorem overflow (s : Slice Shard) (over : Std.Usize.max < capacity s.val) :
    capsIt.sum checked.SumUsize ⟨⟨s,0⟩,()⟩ = fail .integerOverflow ∧
    ∃ r, capsIt.sum wrapping.SumUsize ⟨⟨s,0⟩,()⟩ = ok r ∧
      r.val = capacity s.val % UScalar.size .Usize := by
  obtain ⟨r,run,low⟩ := (counted s).wrappingSum 0#usize
  refine ⟨tooLarge (counted s) 0#usize ?_,r,run,?_⟩
  · simpa [capacity] using over
  · simpa [capacity] using low

variable {σ : Type} [Foreign σ]

theorem cutoff (t : LazyTable) (n : Std.Usize) (small : n.val < 8192) :
    t.batch_name_limit n = ok core.num.Usize.MAX := by
  rw [LazyTable.batch_name_limit,ite_eq_left (show n < 8192#usize from small)]

theorem large (t : LazyTable) (n : Std.Usize) (big : 8192 ≤ n.val) :
    ∃ mode : core.iter.traits.accum.Sum Std.Usize Std.Usize, (mode = checked.SumUsize ∨ mode = wrapping.SumUsize) ∧
      t.batch_name_limit n = (do
        let c ← capsIt.sum mode ⟨⟨t.shards.deref,0⟩,()⟩
        if c.val > n.val / 16 then ok core.num.Usize.MAX else
          let r ← Iterator.max.default lengthsIt core.cmp.OrdUsize ⟨⟨some ⟨t.shards.deref,0⟩,(),none⟩,()⟩
          ok (core.option.Option.unwrap_or r 0#usize)) := by
  obtain ⟨q,div,eq⟩ := UScalar.div_spec n (y := 16#usize) (by simp)
  have no : ¬n < 8192#usize := Nat.not_lt.mpr big
  simp only [LazyTable.batch_name_limit,ite_eq_right no,core.slice.Slice.iter,Iterator.map.default,
    Iterator.flat_map.default,bind_ok,div]
  have same (c : Std.Usize) : (c > q) = (c.val > n.val / 16) := by
    change (q.val < c.val) = _
    rw [eq]
    rfl
  simp only [same]
  refine ⟨_,?_,rfl⟩
  simp

private theorem finish (s : Slice Shard) :
    ∃ z, (do
      let r ← Iterator.max.default lengthsIt core.cmp.OrdUsize ⟨⟨some ⟨s,0⟩,(),none⟩,()⟩
      ok (core.option.Option.unwrap_or r 0#usize)) = ok z ∧ z.val = peak (widths s.val) := by
  obtain ⟨r,run,eq⟩ := maximum (scanned s)
  rw [run,bind_ok]
  exact ⟨_,rfl,by cases r <;> exact eq⟩

/-- Exact policy when capacities fit. The sum counts capacity, not occupancy. -/
theorem policy (t : LazyTable) (n : Std.Usize) (big : 8192 ≤ n.val)
    (fit : capacity t.shards.val ≤ Std.Usize.max) :
    ∃ z, t.batch_name_limit n = ok z ∧ z.val =
      if capacity t.shards.val > n.val / 16 then Std.Usize.max else peak (widths t.shards.val) := by
  obtain ⟨mode,which,run⟩ := large t n big
  obtain ⟨c,check,wrap,val⟩ := (counted t.shards.deref).sumUsize (by simpa only [capacity,alloc.vec.Vec.deref,Slice.from_val] using fit)
  have add : capsIt.sum mode ⟨⟨t.shards.deref,0⟩,()⟩ = ok c := by
    rcases which with rfl | rfl
    · exact check
    · exact wrap
  simp only [alloc.vec.Vec.deref,Slice.from_val] at val
  change c.val = capacity t.shards.val at val
  rw [run,add,bind_ok,val]
  split
  · exact ⟨_,rfl,by simp [core.num.Usize.MAX]⟩
  · obtain ⟨z,h,v⟩ := finish t.shards.deref
    exact ⟨z,h,by simpa only [alloc.vec.Vec.deref,Slice.from_val] using v⟩

/-- Even a wrapped sum changes only the cost decision. No capacity
bound, nonempty shard or alias uniqueness is required for safety. -/
theorem dominates {t : LazyTable} {n z : Std.Usize} (run : t.batch_name_limit n = ok z)
    {x : Std.Usize} (mem : x ∈ widths t.shards.val) : x.val ≤ z.val := by
  have fallback (eq : ok core.num.Usize.MAX = ok z) : x.val ≤ z.val := by
    cases YieldLoop.same_value eq
    simp [core.num.Usize.MAX]
    scalar_tac
  by_cases small : n.val < 8192
  · exact fallback ((cutoff t n small).symm.trans run)
  obtain ⟨_,_,eq⟩ := large t n (Nat.le_of_not_gt small)
  rw [eq] at run
  obtain ⟨c,_,res⟩ := PartialLoop.bound run
  split at res
  · exact fallback res
  · obtain ⟨a,h,v⟩ := finish t.shards.deref
    cases YieldLoop.same_value (h.symm.trans res)
    rw [v]
    simp only [alloc.vec.Vec.deref,Slice.from_val]
    exact below mem

#print axioms widened
#print axioms maximum
#print axioms scanned
#print axioms counted
#print axioms overflow
#print axioms cutoff
#print axioms large
#print axioms policy
#print axioms dominates
end DriverLazyLimit
