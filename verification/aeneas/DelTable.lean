import Straight
import DelMath
import LayoutPlacement

/-! The bytes that relaxation deletes from a section: which tables are accepted, and lookups at one offset. -/
open Aeneas Aeneas.Std Result bald_layout_placement DelMath
namespace DelTable
set_option linter.unusedSimpArgs false

abbrev Pairs := alloc.vec.Vec (Std.U32 × Std.U32)

def num (r : Std.U32 × Std.U32) : Nat × Nat := (r.1.val,r.2.val)

/-- The ranges of a table as numbers. -/
def ranges (d : Pairs) : Ranges := d.val.map num

theorem ranges_length (d : Pairs) : (ranges d).length = d.val.length := by simp [ranges]
theorem ranges_get (d : Pairs) (i : Nat) (x : i < d.val.length) : (ranges d)[i]'(by rwa [ranges_length]) = num d.val[i] := by simp [ranges]

/-- A usable table: the ranges are in order and apart, and end within 32 bits. -/
def Proper (l : Ranges) : Prop := Apart l ∧ ∀ r ∈ l, r.1 + r.2 < 2 ^ 32

/-- `cum[k]` is the length of the first `k` ranges. -/
def Sums (l : Ranges) (cum : List Std.U32) : Prop :=
  cum.length = l.length + 1 ∧ ∀ k (h : k < cum.length), cum[k].val = total (l.take k)

/-- What `try_with_sorted` guarantees. Rebased sites are in order, each once. -/
structure Good (t : SectionDels) : Prop where
  proper : Proper (ranges t.dels)
  sums : Sums (ranges t.dels) t.cum.val
  sites : t.rebase.val.Pairwise fun a b => a.1.val < b.1.val
  /-- A `Vec` of pairs holds at most `isize::MAX` bytes. -/
  room : t.dels.val.length + 9 ≤ Std.Usize.max
  room' : t.rebase.val.length + 9 ≤ Std.Usize.max

theorem at_ {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨_,run,rfl⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i h)
  exact run

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem get_ {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref v) i = ok v.val[i.val]? := by
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,deref_val]

theorem wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
theorem cast_ (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans (show x.val < 2 ^ 32 from x.hmax) (by decide))

theorem small (x : Std.U32) : x.val < 2 ^ 32 := x.hmax

/-- A table is accepted exactly if it is usable, and keeps its ranges and sites. -/
theorem try_with_sorted_exact (d : Pairs) (rebase : SortedRebases) (room : d.val.length + 9 ≤ Std.Usize.max) :
    ∃ o, SectionDels.try_with_sorted d rebase = ok o ∧ (o.isSome = true ↔ Proper (ranges d)) ∧
      ∀ t, o = some t → t.dels = d ∧ t.rebase = rebase ∧ Sums (ranges d) t.cum.val := by
  let Post (o : Option SectionDels) : Prop := (o.isSome = true ↔ Proper (ranges d)) ∧
      ∀ t, o = some t → t.dels = d ∧ t.rebase = rebase ∧ Sums (ranges d) t.cum.val
  -- The first `n` ranges are usable and end by `stop`.
  let Inv : (core.slice.iter.Iter (Std.U32 × Std.U32) × alloc.vec.Vec Std.U32 × Std.U32 × Std.U32) → Prop := fun (i,cum,acc,stop) =>
    i.slice.val = d.val ∧ i.i ≤ d.val.length ∧ Proper ((ranges d).take i.i) ∧ Sums ((ranges d).take i.i) cum.val ∧
    acc.val = total ((ranges d).take i.i) ∧ acc.val ≤ stop.val ∧ (∀ r ∈ (ranges d).take i.i, r.1 + r.2 ≤ stop.val) ∧
    (stop.val = 0 ∨ ∃ r ∈ (ranges d).take i.i, r.1 + r.2 = stop.val)
  suffices h : ∀ (it : core.slice.iter.Iter (Std.U32 × Std.U32)) (cum : alloc.vec.Vec Std.U32), it = ⟨alloc.vec.Vec.deref d,0⟩ → cum.val = [0#u32] →
      WP.spec (SectionDels.try_with_sorted_loop it d rebase cum 0#u32 0#u32) Post by
    obtain ⟨n,add,wadd,_⟩ := Straight.plusSize (alloc.vec.Vec.len d) 1#usize (by
      have : (alloc.vec.Vec.len d).val = d.val.length := by simp
      change _ + 1 ≤ _; omega)
    obtain ⟨cum,push,cv⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity Std.U32 n) 0#u32 (by
      simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]; scalar_tac))
    obtain ⟨o,run,post⟩ := Straight.result (h _ cum rfl (by rw [cv]; simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]))
    refine ⟨o,?_,post⟩
    unfold SectionDels.try_with_sorted
    simp only [add,wadd,lift,bind_ok,push]
    exact (Straight.pass (x := (⟨alloc.vec.Vec.deref d,0⟩ : core.slice.iter.Iter (Std.U32 × Std.U32))) rfl _).trans run
  intro it cum hi hc
  unfold SectionDels.try_with_sorted_loop
  refine loop.spec_decr_nat (fun x => d.val.length - x.1.i) Inv Post _ _ ?_ ?_
  · rintro ⟨i,cum,acc,stop⟩ ⟨same,le,proper,sums,acc_is,acc_le,ends,reached⟩
    change i.slice.val = d.val at same
    change i.i ≤ d.val.length at le
    change Proper ((ranges d).take i.i) at proper
    change Sums ((ranges d).take i.i) cum.val at sums
    change acc.val = total ((ranges d).take i.i) at acc_is
    change acc.val ≤ stop.val at acc_le
    have none_ (no : ¬ Proper (ranges d)) : Post none := by
      refine ⟨⟨fun h => ?_,fun h => absurd h no⟩,fun _ h => ?_⟩ <;> simp at h
    have len := ranges_length d
    change WP.spec (SectionDels.try_with_sorted_loop.body d rebase i cum acc stop) _
    unfold SectionDels.try_with_sorted_loop.body
    by_cases h : i.i < d.val.length
    swap
    · have stop_ : core.slice.iter.IteratorSliceIter.next i = ok (none,i) := by
        unfold core.slice.iter.IteratorSliceIter.next
        exact dite_eq_right (show ¬ i.i < i.slice.len by simpa [same] using h)
      simp only [stop_,uncurry,bind_ok,WP.spec_ok]
      have all : (ranges d).take i.i = ranges d := List.take_of_length_le (by omega)
      rw [all] at proper sums
      change _ ∧ _
      exact ⟨⟨fun _ => proper,fun _ => rfl⟩,fun t e => by cases e; exact ⟨rfl,rfl,sums⟩⟩
    have x : i.i < (ranges d).length := by omega
    have item : core.slice.iter.IteratorSliceIter.next i = ok (some d.val[i.i],⟨i.slice,i.i + 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show i.i < i.slice.len by simpa [same] using h)]
      exact congrArg (fun z => ok (some z,_)) (List.getElem_of_eq same _)
    have here := ranges_get d i.i h
    have more : (ranges d).take (i.i + 1) = (ranges d).take i.i ++ [(ranges d)[i.i]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem x]; rfl
    have mem : (ranges d)[i.i] ∈ ranges d := List.getElem_mem x
    simp only [bind_ok,item]
    generalize d.val[i.i] = r at here
    obtain ⟨start,count⟩ := r
    rw [here] at mem more
    simp only [num] at mem more here
    simp only [uncurry]
    by_cases c1 : start.val < stop.val
    · rw [ite_eq_left (show start < stop from c1)]
      simp only [WP.spec_ok]
      refine none_ fun p => ?_
      rcases reached with z | ⟨r,m,e⟩
      · change stop.val = 0 at z; omega
      · change r.1 + r.2 = stop.val at e
        obtain ⟨j,y,rfl⟩ := List.mem_iff_getElem.mp m
        have y' : j < i.i := by simp at y; omega
        rw [List.getElem_take] at e
        have := order p.1 j i.i x y'
        rw [here] at this
        have : (ranges d)[j].1 + (ranges d)[j].2 ≤ start.val := this
        omega
    rw [ite_eq_right (show ¬ start < stop from c1)]
    have spec := Std.U32.checked_add_bv_spec start count
    simp only [lift,bind_ok]
    cases sum : Std.U32.checked_add start count with
    | none =>
      rw [sum] at spec
      have spec : start.val + count.val > Std.U32.max := spec
      simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual,WP.spec_ok]
      refine none_ fun p => ?_
      have : start.val + count.val < 2 ^ 32 := p.2 _ mem
      scalar_tac
    | some next =>
    rw [sum] at spec
    have nv : next.val = start.val + count.val := spec.2.1
    have ns := next.hmax
    change next.val < 2 ^ 32 at ns
    obtain ⟨acc',add,wadd,av⟩ := Straight.plus32 acc count (by scalar_tac)
    obtain ⟨cum',push,cv⟩ := Straight.result (alloc.vec.Vec.push_spec cum acc' (by
      have := sums.1; rw [List.length_take] at this; change cum.val.length < _; omega))
    simp only [core.option.Try.branch,bind_ok,add,wadd,push,WP.spec_ok]
    have total_is : total ((ranges d).take (i.i + 1)) = acc.val + count.val := by
      rw [step _ _ x,← acc_is,here]
    refine ⟨⟨same,h,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
    · change Apart ((ranges d).take (i.i + 1))
      rw [more]
      refine List.pairwise_append.mpr ⟨proper.1,List.pairwise_singleton _ _,fun a m b n => ?_⟩
      rw [List.mem_singleton] at n
      have : a.1 + a.2 ≤ stop.val := ends a m
      rw [n]; change a.1 + a.2 ≤ start.val; omega
    · intro r m
      change r ∈ (ranges d).take (i.i + 1) at m
      rw [more,List.mem_append,List.mem_singleton] at m
      rcases m with m | rfl
      · exact proper.2 r m
      · change start.val + count.val < _; omega
    · change cum'.val.length = ((ranges d).take (i.i + 1)).length + 1
      have := sums.1
      rw [cv,List.length_append,this,List.length_take,List.length_take,List.length_singleton]; omega
    · intro k hk
      change k < cum'.val.length at hk
      change cum'.val[k].val = total (((ranges d).take (i.i + 1)).take k)
      have size : cum.val.length = i.i + 1 := by rw [sums.1,List.length_take]; omega
      rw [cv,List.length_append,List.length_singleton] at hk
      simp only [cv]
      by_cases last : k < cum.val.length
      · rw [List.getElem_append_left last,sums.2 k last,List.take_take,List.take_take]; congr 2; omega
      · have : k = i.i + 1 := by omega
        subst this
        rw [List.getElem_append_right (by omega),List.take_take,Nat.min_self,total_is]
        simp [av]
    · change acc'.val = total ((ranges d).take (i.i + 1)); rw [total_is,av]
    · omega
    · intro r m
      change r ∈ (ranges d).take (i.i + 1) at m
      rw [more,List.mem_append,List.mem_singleton] at m
      rcases m with m | rfl
      · have : r.1 + r.2 ≤ stop.val := ends r m
        omega
      · change start.val + count.val ≤ _; omega
    · refine .inr ⟨(start.val,count.val),?_,nv.symm⟩
      change _ ∈ (ranges d).take (i.i + 1)
      rw [more]; simp
    · omega
  · subst hi
    refine ⟨deref_val d,Nat.zero_le _,⟨List.Pairwise.nil,fun _ m => by simp at m⟩,⟨by rw [hc]; simp,fun k h => ?_⟩,by simp [total],Nat.le_refl _,fun _ m => by simp at m,.inl rfl⟩
    have : k = 0 := by rw [hc] at h; simpa using h
    subst this; simp [hc,total]

/-! Lookups at one offset. -/

theorem started (t : SectionDels) (off : Std.U64) (good : Good t) (P : Type) (pred : core.ops.function.FnMut P (Std.U32 × Std.U32) Bool) (p : P)
    (same : ∀ r, pred.call_mut p r = ok (decide (r.1.val ≤ off.val),p)) :
    ∃ k, core.slice.Slice.partition_point pred (alloc.vec.Vec.deref t.dels) p = ok k ∧ k.val = begun (ranges t.dels) off.val := by
  have len : begun (ranges t.dels) off.val ≤ t.dels.val.length := by rw [← ranges_length]; exact List.countP_le_length
  exact Straight.result (core.slice.Slice.partition_point.spec pred (alloc.vec.Vec.deref t.dels) p _ (by rw [deref_val]; exact len)
    (fun i h => by
      have h' : i < t.dels.val.length := by rw [deref_val] at h; exact h
      rw [same]
      have := begun_iff good.proper.1 off.val i (by rwa [ranges_length])
      rw [ranges_get _ _ h'] at this
      simp only [deref_val]
      congr 2
      exact decide_eq_decide.mpr this))

theorem ended (t : SectionDels) (off : Std.U64) (good : Good t) (P : Type) (pred : core.ops.function.FnMut P (Std.U32 × Std.U32) Bool) (p : P)
    (same : ∀ r, pred.call_mut p r = ok (decide (r.1.val + r.2.val ≤ off.val),p)) :
    ∃ k, core.slice.Slice.partition_point pred (alloc.vec.Vec.deref t.dels) p = ok k ∧ k.val = finished (ranges t.dels) off.val := by
  have len : finished (ranges t.dels) off.val ≤ t.dels.val.length := by rw [← ranges_length]; exact List.countP_le_length
  exact Straight.result (core.slice.Slice.partition_point.spec pred (alloc.vec.Vec.deref t.dels) p _ (by rw [deref_val]; exact len)
    (fun i h => by
      have h' : i < t.dels.val.length := by rw [deref_val] at h; exact h
      rw [same]
      have := finished_iff good.proper.1 off.val i (by rwa [ranges_length])
      rw [ranges_get _ _ h'] at this
      simp only [deref_val]
      congr 2
      exact decide_eq_decide.mpr this))

theorem sum_at (t : SectionDels) (good : Good t) (k : Std.Usize) (h : k.val ≤ t.dels.val.length) :
    ∃ v : Std.U32, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) t.cum k = ok v ∧ v.val = total ((ranges t.dels).take k.val) := by
  have x : k.val < t.cum.val.length := by rw [good.sums.1,ranges_length]; omega
  exact ⟨_,at_ t.cum k x,good.sums.2 k.val x⟩

/-- A boundary moves down by the deleted bytes before it. Inside a deleted range it moves to the range's start. -/
theorem remap_boundary_exact (t : SectionDels) (good : Good t) (off : Std.U64) :
    ∃ v, SectionDels.remap_boundary t off = ok v ∧ v.val + clipped (ranges t.dels) off.val = off.val := by
  have len := ranges_length t.dels
  obtain ⟨k,find,kv⟩ := started t off good _
    SectionDels.remap_boundary.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU32U32Bool off (fun r => by
      refine (Straight.pass (x := core.convert.num.FromU64U32.from r.1) rfl _).trans ?_
      rfl)
  have top : k.val ≤ t.dels.val.length := by rw [kv,← len]; exact List.countP_le_length
  unfold SectionDels.remap_boundary
  simp only [find,bind_ok]
  rcases clipped_eq good.proper.1 off.val with ⟨zero,none_⟩ | ⟨j,x,is,cut⟩
  · rw [ite_eq_right (show ¬ k > 0#usize by change ¬ 0 < k.val; omega)]
    obtain ⟨c,run,cv⟩ := sum_at t good k top
    have cv : c.val = 0 := by rw [cv,kv,zero]; simp [total]
    obtain ⟨v,sub,wsub,vv⟩ := Straight.minus64 off (core.convert.num.FromU64U32.from c) (by rw [wide]; omega)
    refine ⟨v,?_,by rw [none_,vv,wide]; omega⟩
    simp only [run,lift,bind_ok,sub,wsub]
  · rw [ite_eq_left (show k > 0#usize by change 0 < k.val; omega)]
    obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize k 1#usize (by change 1 ≤ k.val; omega)
    have iv : i.val = j := by have : i.val = k.val - 1 := iv; omega
    have x' : j < t.dels.val.length := by omega
    have get := at_ t.dels i (by omega)
    have here := ranges_get t.dels j x'
    simp only [iv] at get
    have low := fits good.proper.1 j x
    have begins := (begun_iff good.proper.1 off.val j x).mpr (by omega)
    have bound := good.proper.2 _ (List.getElem_mem x)
    have next := step (ranges t.dels) j x
    rw [here] at low begins bound cut next
    generalize t.dels.val[j] = r at get low begins bound cut next
    obtain ⟨start,count⟩ := r
    simp only [num] at low begins bound cut next
    obtain ⟨stop,add,wadd,sv⟩ := Straight.plus64 (core.convert.num.FromU64U32.from start) (core.convert.num.FromU64U32.from count)
      (by rw [wide,wide]; scalar_tac)
    rw [wide,wide] at sv
    simp only [sub,wsub,lift,bind_ok,get,uncurry,add,wadd]
    by_cases c : off.val < stop.val
    · rw [ite_eq_left (show off < stop from c)]
      obtain ⟨m,run,mv⟩ := sum_at t good i (by omega)
      rw [iv] at mv
      obtain ⟨v,sub,wsub,vv⟩ := Straight.minus64 (core.convert.num.FromU64U32.from start) (core.convert.num.FromU64U32.from m) (by rw [wide,wide]; omega)
      rw [wide,wide] at vv
      exact ⟨v,by simp only [run,lift,bind_ok,sub,wsub],by omega⟩
    · rw [ite_eq_right (show ¬ off < stop from c)]
      obtain ⟨m,run,mv⟩ := sum_at t good k top
      rw [kv,is,next] at mv
      obtain ⟨v,sub,wsub,vv⟩ := Straight.minus64 off (core.convert.num.FromU64U32.from m) (by rw [wide]; omega)
      rw [wide] at vv
      exact ⟨v,by simp only [run,lift,bind_ok,sub,wsub],by omega⟩

/-- Boundaries keep their order. -/
theorem remap_boundary_mono (t : SectionDels) (good : Good t) (a b : Std.U64) (le : a.val ≤ b.val) :
    ∃ x y, SectionDels.remap_boundary t a = ok x ∧ SectionDels.remap_boundary t b = ok y ∧ x.val ≤ y.val := by
  obtain ⟨x,run,xv⟩ := remap_boundary_exact t good a
  obtain ⟨y,run',yv⟩ := remap_boundary_exact t good b
  have := kept_mono good.proper.1 le
  exact ⟨x,y,run,run',by omega⟩

#print axioms try_with_sorted_exact
#print axioms remap_boundary_exact
#print axioms remap_boundary_mono

end DelTable
