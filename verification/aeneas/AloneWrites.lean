import AnyOrder
import ElfReplaceElf
import YieldLoop

/-! Which writes of a patch meet no other one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_elf
open core.iter.traits.iterator (Iterator)
open PartialLoop (Gives)
open AnyOrder (Apart Covers)
namespace AloneWrites
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Write := Std.U64 × alloc.vec.Vec Std.U8
/-- A write as numbers. -/
def plain (w : Write) : AnyOrder.W Std.U8 := (w.1.val,w.2.val)

/-- A row of the sweep: the start of a write and its number. -/
abbrev Row := Std.U64 × Std.Usize

private theorem sorts : core.slice.Slice.KeyOrder alone.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64UsizeU64
    core.cmp.OrdU64 () (fun a b : Row => decide (a.1.val < b.1.val)) := by
  refine ⟨⟨fun r => r.1,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · simp [core.cmp.impls.PartialOrdU64.lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

theorem fits_exact (length : Std.Usize) (start : Std.U64) (size : Std.Usize) : Gives (write_fits length start size) fun b =>
    b = true → start.val + size.val ≤ length.val := by
  intro b ran yes
  subst yes
  obtain ⟨r,conv,small,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec start)
  unfold write_fits at ran
  simp only [conv,bind_ok] at ran
  by_cases h : start.val ≤ Std.Usize.max
  · obtain ⟨x,rfl,same⟩ := small h
    simp only [core.result.Result.ok,core.option.Option.and_then,bind_ok,bind_tc_ok,
      write_fits.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once] at ran
    have sum := Std.Usize.checked_add_bv_spec x size
    cases e : Std.Usize.checked_add x size with
    | none => rw [e] at ran; simp [core.option.Option.is_none_or] at ran
    | some y =>
      rw [e] at ran sum
      simp [core.option.Option.is_none_or,write_fits.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once] at ran
      have := sum.2.1
      scalar_tac
  · obtain rfl := big (by omega)
    simp [core.result.Result.ok,core.option.Option.and_then,core.option.Option.is_none_or] at ran

/-- What the sweep knows about the writes that it has passed. -/
structure Swept (writes : List Write) (length : Nat) (before : List Row) (al : List Bool) (reach : Nat) (furthest : Nat) : Prop where
  size : al.length = writes.length
  fits : ∀ p ∈ before, ∀ w, writes[p.2.val]? = some w → w.1.val + w.2.val.length ≤ length
  under : ∀ p ∈ before, ∀ w, writes[p.2.val]? = some w → w.1.val + w.2.val.length ≤ reach
  top : reach = 0 ∨ ∃ p ∈ before, p.2.val = furthest ∧ ∃ w, writes[p.2.val]? = some w ∧ w.1.val + w.2.val.length = reach
  apart : ∀ p ∈ before, ∀ q ∈ before, p.2.val ≠ q.2.val → al[p.2.val]? = some true →
    ∀ v w, writes[p.2.val]? = some v → writes[q.2.val]? = some w → Apart (plain v) (plain w)

theorem Swept.next {writes : List Write} {length : Nat} {before : List Row} {al al' : List Bool} {reach furthest reach' furthest' : Nat}
    (h : Swept writes length before al reach furthest) {x : Row} {w : Write} (is : writes[x.2.val]? = some w)
    (later : ∀ p ∈ before, ∀ v, writes[p.2.val]? = some v → v.1.val ≤ w.1.val) (fit : w.1.val + w.2.val.length ≤ length)
    (marks : al' = if w.1.val < reach then (al.set x.2.val false).set furthest false else al)
    (moves : if w.1.val + w.2.val.length > reach then reach' = w.1.val + w.2.val.length ∧ furthest' = x.2.val
      else reach' = reach ∧ furthest' = furthest) : Swept writes length (before ++ [x]) al' reach' furthest' := by
  obtain ⟨size,fits,under,top,apart⟩ := h
  have old : ∀ i : Nat, al'[i]? = some true → al[i]? = some true ∧ (w.1.val < reach → i ≠ x.2.val ∧ i ≠ furthest) := by
    intro i t
    subst marks
    split at t
    · rename_i lt
      simp only [List.getElem?_set] at t
      by_cases a : furthest = i <;> by_cases b : x.2.val = i <;> simp_all
      exact ⟨fun h => b h.symm,fun h => a h.symm⟩
    · rename_i ge; exact ⟨t,fun lt => absurd lt ge⟩
  -- A marked write that was passed ends before the new one starts.
  have clear : ∀ p ∈ before, al'[p.2.val]? = some true → ∀ v, writes[p.2.val]? = some v → v.1.val + v.2.val.length ≤ w.1.val := by
    intro p m t v at_
    obtain ⟨t,far⟩ := old _ t
    have u := under p m v at_
    by_cases lt : w.1.val < reach
    · rcases top with z | ⟨q,mq,num,y,hy,ends⟩
      · omega
      · have := apart p m q mq (by rw [num]; exact (far lt).2) t v y at_ hy
        have a := later p m v at_
        have b := later q mq y hy
        simp only [Apart,plain] at this
        omega
    · omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · subst marks; split <;> simp [size]
  · intro p m v at_
    rcases List.mem_append.mp m with m | m
    · exact fits p m v at_
    · obtain rfl := List.mem_singleton.mp m
      rw [is] at at_; cases at_; exact fit
  · intro p m v at_
    rcases List.mem_append.mp m with m | m
    · have := under p m v at_
      split at moves <;> omega
    · obtain rfl := List.mem_singleton.mp m
      rw [is] at at_; cases at_
      split at moves <;> omega
  · split at moves
    · exact .inr ⟨x,by simp,moves.2.symm,w,is,moves.1.symm⟩
    · rw [moves.1,moves.2]
      rcases top with z | ⟨q,m,rest⟩
      · exact .inl z
      · exact .inr ⟨q,by simp [m],rest⟩
  · intro p mp q mq ne t u v hu hv
    rcases List.mem_append.mp mp with np | np <;> rcases List.mem_append.mp mq with nq | nq
    · exact apart p np q nq ne (old _ t).1 u v hu hv
    · obtain rfl := List.mem_singleton.mp nq
      rw [is] at hv; cases hv
      exact .inl (clear p np t u hu)
    · obtain rfl := List.mem_singleton.mp np
      rw [is] at hu; cases hu
      have := under q nq v hv
      exact .inr (show _ ≤ w.1.val by have : ¬ w.1.val < reach := fun lt => ((old _ t).2 lt).1 rfl
                                      show v.1.val + v.2.val.length ≤ _; omega)
    · obtain rfl := List.mem_singleton.mp np
      obtain rfl := List.mem_singleton.mp nq
      exact absurd rfl ne

theorem got_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

/-- **Alone.** If the sweep returns marks, every write is within the file, and one with a mark meets no other write. -/
theorem alone_exact (writes : Slice Write) (length : Std.Usize) : Gives (alone writes length) fun r => ∀ al, r = some al →
    al.val.length = writes.val.length ∧ (∀ w ∈ writes.val, w.1.val + w.2.val.length ≤ length.val) ∧
      (writes.val.zip al.val).Pairwise fun v w => v.2 = true ∨ w.2 = true → Apart (plain v.1) (plain w.1) := by
  obtain ⟨rows,yields,are,numbers⟩ := YieldLoop.numbered_at writes
  let row (p : Std.Usize × Write) : Row := (p.2.1,p.1)
  have mapped := yields.map alone.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64VecU8PairU64Usize () row fun _ _ => rfl
  have count : rows.length = writes.val.length := by rw [← are,List.length_map]
  obtain ⟨v,made,vals⟩ := mapped.collect (by rw [List.length_map,count]; exact writes.property)
  unfold alone
  refine Gives.step fun i e => ?_
  obtain rfl : (⟨writes,0⟩ : core.slice.iter.Iter Write) = i := by simpa [core.slice.Slice.iter] using e
  refine Gives.step fun i e => ?_
  obtain rfl : (⟨⟨writes,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Write)) = i := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using e
  refine Gives.step fun i e => ?_
  obtain rfl := YieldLoop.same_value ((show ok _ = _ from e))
  refine Gives.step fun u e => ?_
  obtain rfl := YieldLoop.same_value (made.symm.trans e)
  obtain ⟨s,sorted,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ v.slice () _ sorts)
  have view : v.slice.val = v.val := rfl
  rw [view,vals] at perm
  -- The rows of the sweep are the writes, each once.
  have at_ : ∀ k (lt : k < rows.length), rows[k].1.val = k ∧ writes.val[k]? = some rows[k].2 := by
    intro k lt
    have := numbers (rows.take k) rows[k] (rows.drop (k + 1)) (by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop])
    refine ⟨by rw [this,List.length_take]; omega,?_⟩
    rw [← are,List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
  have each : ∀ x ∈ s.val, ∃ w, writes.val[x.2.val]? = some w ∧ x.1 = w.1 := by
    intro x m
    obtain ⟨p,o,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp m)
    obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem o
    exact ⟨_,by rw [show (row rows[k]).2.val = k from (at_ k lt).1]; exact (at_ k lt).2,rfl⟩
  have found : ∀ (k : Nat) w, writes.val[k]? = some w → ∃ x ∈ s.val, x.2.val = k := by
    intro k w h
    have lt : k < rows.length := by rw [count]; exact (List.getElem?_eq_some_iff.mp h).1
    exact ⟨row rows[k],perm.mem_iff.mpr (List.mem_map_of_mem (List.getElem_mem lt)),(at_ k lt).1⟩
  have once : s.val.Pairwise fun x y => x.2.val ≠ y.2.val := by
    rw [perm.pairwise_iff (fun h => h.symm),List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    show rows[i].1.val ≠ rows[j].1.val
    rw [(at_ i hi).1,(at_ j hj).1]; omega
  have order := order.and once
  refine Gives.step fun ⟨u,back⟩ e => ?_
  obtain ⟨rfl,rfl⟩ : v.slice = u ∧ (fun s => ⟨s⟩) = back := by simpa [alloc.vec.Vec.deref_mut,lift] using e
  refine Gives.step fun t e => ?_
  obtain rfl := YieldLoop.same_value (sorted.symm.trans e)
  refine Gives.step fun flags full => ?_
  have full := YieldLoop.filled _ _ _ (fun _ => rfl) flags full
  refine Gives.step fun it e => ?_
  obtain rfl := YieldLoop.same_value (show ok (⟨s⟩ : alloc.vec.Vec Row) = _ from e)
  unfold alone_loop
  refine YieldLoop.ordered (core.iter.traits.iterator.Iterator.Yields.ofVec (⟨s⟩ : alloc.vec.Vec Row))
    (fun it (a : alloc.vec.Vec Bool × Std.U64 × Std.Usize) => (it,a.1,a.2.1,a.2.2))
    (fun before a => Swept writes.val length.val before a.1.val a.2.1.val a.2.2.val) ?_ ?_
    (a := (flags,0#u64,0#usize)) ⟨by simp [full],by simp,by simp,.inl rfl,by simp⟩
  · rintro i j ⟨start,n⟩ ⟨al,reach,furthest⟩ before rest next whole here
    have whole : before ++ (start,n) :: rest = s.val := whole
    have mem : ∀ p ∈ before ++ (start,n) :: rest, p ∈ s.val := fun p m => whole ▸ m
    obtain ⟨w,is,rfl⟩ := each (start,n) (mem _ (by simp))
    dsimp only at is here ⊢
    unfold alone_loop.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    refine Gives.step fun w' got => ?_
    obtain rfl : w = w' := Option.some.inj (is.symm.trans (got_slice _ got))
    refine Gives.step fun b fit => ?_
    have fit := fits_exact _ _ _ b fit
    cases b with
    | false => exact Gives.ret (by simp)
    | true =>
      have fit := fit rfl
      have sizes : (alloc.vec.Vec.len w.2).val = w.2.val.length := by simp
      rw [sizes] at fit
      have small : length.val < 2^64 := by
        refine Nat.lt_of_lt_of_le length.bv.isLt (Nat.pow_le_pow_right (by omega) ?_)
        rcases System.Platform.numBits_eq with h | h <;> omega
      simp only [ite_true]
      refine Gives.step (m := (if w.1 < reach then _ else _ : Result _)) fun al' marked => ?_
      have marks : al'.val = if w.1.val < reach.val then (al.val.set n.val false).set furthest.val false else al.val := by
        split at marked
        · rename_i lt
          rw [ite_eq_left (by simpa using lt)]
          revert marked
          refine (show Gives _ (fun al' : alloc.vec.Vec Bool => al'.val = _) from ?_) al'
          refine Gives.step fun ⟨a,f⟩ one => Gives.step fun ⟨b,g⟩ two => Gives.ret ?_
          rw [(PartialLoop.got_mut _ two).2,(PartialLoop.got_mut _ one).2]
        · rename_i ge
          rw [ite_eq_right (by simpa using ge)]
          have : al = al' := by simpa using marked
          rw [this]
      refine Gives.step fun size wide => ?_
      have wide : size.val = w.2.val.length := by
        have : UScalar.cast .U64 (alloc.vec.Vec.len w.2) = size := by simpa [lift] using wide
        rw [← this,UScalar.cast_val_eq,sizes]
        exact Nat.mod_eq_of_lt (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)
      refine Gives.step fun stop sum => ?_
      have sum : stop.val = w.1.val + w.2.val.length := by
        rw [← wide]
        exact PartialLoop.Sum.val (by first | exact .inl sum | exact .inr (by simpa [lift] using sum)) (by omega)
      have order' := List.pairwise_append.mp (whole.symm ▸ order)
      have later : ∀ p ∈ before, ∀ v, writes.val[p.2.val]? = some v → v.1.val ≤ w.1.val := by
        intro p m v h
        obtain ⟨v',h',eq⟩ := each p (mem p (by simp [m]))
        rw [h] at h'; cases h'
        have := (order'.2.2 p m _ List.mem_cons_self).1
        simpa [eq] using this
      split
      · rename_i more
        refine Gives.ret ⟨(al',stop,n),rfl,here.next is later fit marks ?_⟩
        rw [ite_eq_left (by have : reach.val < stop.val := by simpa using more
                            omega)]
        exact ⟨sum,rfl⟩
      · rename_i more
        refine Gives.ret ⟨(al',reach,furthest),rfl,here.next is later fit marks ?_⟩
        rw [ite_eq_right (by have : ¬ reach.val < stop.val := by simpa using more
                             omega)]
        exact ⟨rfl,rfl⟩
  · rintro i j ⟨al,reach,furthest⟩ next ⟨size,fits,_,_,apart⟩
    dsimp only at size fits apart ⊢
    unfold alone_loop.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    refine Gives.ret fun al' eq => ?_
    cases eq
    refine ⟨size,fun w m => ?_,?_⟩
    · obtain ⟨k,h⟩ := List.getElem?_of_mem m
      obtain ⟨x,mx,rfl⟩ := found k w h
      exact fits x mx w h
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb lt marked
      have la : a < writes.val.length ∧ a < al.val.length := by simpa using ha
      have lb : b < writes.val.length ∧ b < al.val.length := by simpa using hb
      have ga := List.getElem?_eq_getElem la.1
      have gb := List.getElem?_eq_getElem lb.1
      obtain ⟨x,mx,rfl⟩ := found a _ ga
      obtain ⟨y,my,rfl⟩ := found b _ gb
      simp only [List.getElem_zip] at marked ⊢
      rcases marked with h | h
      · exact apart x mx y my (by omega) (by rw [List.getElem?_eq_getElem la.2,h]) _ _ ga gb
      · exact (apart y my x mx (by omega) (by rw [List.getElem?_eq_getElem lb.2,h]) _ _ gb ga).symm

#print axioms alone_exact
end AloneWrites
