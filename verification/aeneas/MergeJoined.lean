import MergeNamed
import ParLaws

/-! What the steps of `dedup_named` around the shards give: the limits that it checks, the shards in order and the tables that it expands. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → ys.length = xs.length ∧
    ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = ok y
  | [], ys, ran => by
    obtain rfl := (show [] = ys by simpa [bald_par.each] using ran)
    simp
  | x :: xs, ys, ran => by
    simp only [bald_par.each] at ran
    obtain ⟨y,one,ran⟩ := bound ran
    obtain ⟨rest,two,ran⟩ := bound ran
    obtain rfl := (show y :: rest = ys by simpa using ran)
    obtain ⟨long,all⟩ := each_at two
    refine ⟨by simp [long],fun i z at_ => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at at_ ⊢; subst at_; exact ⟨y,rfl,one⟩
    | succ i => simp only [List.getElem?_cons_succ] at at_ ⊢; exact all i z at_

/-- A parallel map over `0..n` calls the closure for each number, and collects in order. -/
theorem range_collected {F R : Type} (fn : core.ops.function.Fn F Std.Usize R) (f : F) (par : bald_par.Par) (n : Std.Usize) {v : alloc.vec.Vec R}
    (ran : rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator
        (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger) fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨⟨par,⟨0#usize,n⟩⟩,f⟩ = ok v) :
    v.val.length = n.val ∧ ∀ i : Std.Usize, i.val < n.val → ∃ y, v.val[i.val]? = some y ∧ fn.call f i = ok y := by
  have items : ParLaws.Gives (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger)
      (⟨par,⟨0#usize,n⟩⟩ : rayon.range.Iter Std.Usize) (rayon.range.IterUsize.items ⟨0#usize,n⟩) := ⟨_,rfl,ParLaws.of_all _ _⟩
  obtain ⟨long,all⟩ := each_at (ParLaws.collect_map items fn f ran)
  refine ⟨by rw [long]; simp [rayon.range.IterUsize.items],fun i lt => all i.val i ?_⟩
  simp only [rayon.range.IterUsize.items]
  rw [List.getElem?_eq_getElem (by simpa using lt)]
  simp only [List.getElem_ofFn,Option.some.injEq]
  exact UScalar.eq_of_val_eq (by simp)

/-- A parallel map over the elements of a list with their numbers. -/
theorem enumerated {T F R : Type} (fn : core.ops.function.Fn F (Std.Usize × T) R) (f : F) (par : bald_par.Par) (s : Slice T) {v : alloc.vec.Vec R}
    (ran : rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator
        (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT T)) fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨⟨⟨par,s⟩⟩,f⟩ = ok v) :
    v.val.length = s.val.length ∧ ∀ (j : Nat) (x : T), s.val[j]? = some x → ∃ (i : Std.Usize) (y : R), i.val = j ∧ v.val[j]? = some y ∧ fn.call f (i,x) = ok y := by
  obtain ⟨out,numbered,items,places⟩ := ParLaws.numbered_ok s.val 0 (by have := s.property; omega)
  obtain ⟨long,all⟩ := each_at (ParLaws.collect_map (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT T)
    (ParLaws.gives_iter par s) numbered) fn f ran)
  have size : out.length = s.val.length := by rw [← items]; simp
  refine ⟨long.trans size,fun j x at_ => ?_⟩
  have lt : j < out.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨y,here,call⟩ := all j out[j] (List.getElem?_eq_getElem lt)
  have one := congrArg (·[j]?) places
  have two := congrArg (·[j]?) items
  simp only [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,at_,Option.some.injEq] at one two
  rw [List.getElem?_range' (by rw [← size]; exact lt)] at one
  refine ⟨out[j].1,y,by simpa using one,here,?_⟩
  rw [← two]; exact call

/-- The sum of a slice, if it fits. -/
theorem slice_sum (s : Slice Std.Usize) (add : Std.Usize → Std.Usize → Result Std.Usize)
    (right : ∀ a b, a.val + b.val ≤ Std.Usize.max → Gives (add a b) fun c => c.val = a.val + b.val) (fits : (s.val.map (·.val)).sum ≤ Std.Usize.max) :
    Gives (core.iter.traits.accum.integerSum 0#usize add (core.iter.traits.iterator.IteratorSliceIter Std.Usize) ⟨s,0⟩) fun n => n.val = (s.val.map (·.val)).sum := by
  unfold core.iter.traits.accum.integerSum
  refine Gives.loops (fun x => x.1.slice = s ∧ x.2.val = ((s.val.take x.1.i).map (·.val)).sum) ?_ ⟨rfl,by simp⟩
  rintro ⟨⟨s',i⟩,total⟩ ⟨rfl,so⟩
  dsimp only at so
  unfold core.iter.traits.accum.sumStep
  dsimp only [core.iter.traits.iterator.IteratorSliceIter]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i lt
    simp only [bind_ok]
    have at_ : s'.val[i]? = some s'.val[i] := List.getElem?_eq_getElem (by simpa using lt)
    have more : ((s'.val.take (i+1)).map (·.val)).sum = total.val + s'.val[i].val := by
      rw [List.take_add_one,at_,List.map_append,List.sum_append,so]; simp
    have below : ((s'.val.take (i+1)).map (·.val)).sum ≤ (s'.val.map (·.val)).sum := by rw [List.map_take]; exact take_total _ _
    refine Gives.step fun sum ran => Gives.ret ⟨rfl,?_⟩
    rw [more]
    exact right total _ (by have := more; simp only [Slice.getElem_Nat_eq] at *; omega) sum ran
  · rename_i ge
    simp only [bind_ok]
    refine Gives.ret ?_
    dsimp only
    rw [so,List.take_of_length_le (by simpa using ge)]

/-- No element is larger than the maximum. -/
theorem slice_max (s : Slice Std.U64) :
    Gives (core.iter.traits.iterator.Iterator.max.default (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.U64) core.marker.CopyU64)
      core.cmp.OrdU64 ⟨⟨s,0⟩⟩) fun o => ∀ x ∈ s.val, x.val ≤ (o.getD 1#u64).val := by
  unfold core.iter.traits.iterator.Iterator.max.default core.iter.traits.iterator.Iterator.fold.default
  refine Gives.loops (fun x => x.1.it.slice = s ∧ ∀ y ∈ s.val.take x.1.it.i, ∃ b, x.2.1 = some b ∧ y.val ≤ b.val) ?_ ⟨rfl,by simp⟩
  rintro ⟨⟨⟨s',i⟩⟩,best,_⟩ ⟨rfl,so⟩
  dsimp only at so
  dsimp only [core.iter.traits.iterator.IteratorCopied,core.iter.adapters.copied.IteratorCopied.next,core.iter.traits.iterator.IteratorSliceIter]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i lt
    simp only [bind_ok]
    have at_ : s'.val[i]? = some s'.val[i] := List.getElem?_eq_getElem (by simpa using lt)
    have both (b : Std.U64) (old : ∀ y ∈ s'.val.take i, y.val ≤ b.val) (new : s'.val[i].val ≤ b.val) : ∀ y ∈ s'.val.take (i+1), ∃ c, some b = some c ∧ y.val ≤ c.val := by
      intro y my
      rw [List.take_add_one,at_] at my
      rcases List.mem_append.mp my with my | my
      · exact ⟨b,rfl,old y my⟩
      · simp only [Option.toList_some,List.mem_singleton] at my; rw [my]; exact ⟨b,rfl,new⟩
    refine Gives.step fun r0 first => ?_
    obtain rfl := (show (_,_) = r0 by simpa using first)
    refine Gives.step fun r ran => Gives.ret ⟨rfl,?_⟩
    obtain ⟨a,step,ran⟩ := bound ran
    obtain rfl := (show (a,_) = r by simpa using ran)
    dsimp only at step ⊢
    cases best with
    | none =>
      simp only [core.iter.traits.iterator.Iterator.max.default.step] at step
      obtain rfl := (show some _ = a by simpa using step)
      refine both _ (fun y my => ?_) (le_refl _)
      obtain ⟨b,no,_⟩ := so y my
      cases no
    | some b =>
      simp only [core.iter.traits.iterator.Iterator.max.default.step,core.cmp.OrdU64] at step
      obtain ⟨o,cmp,step⟩ := bound step
      have old : ∀ y ∈ s'.val.take i, y.val ≤ b.val := by intro y my; obtain ⟨c,eq,le⟩ := so y my; cases eq; exact le
      obtain rfl := (show some _ = a by simpa using step)
      simp only [core.cmp.impls.OrdU64.cmp,ok.injEq] at cmp
      replace cmp : compare b.val s'.val[i].val = o := cmp
      split
      · rename_i gt
        rw [gt] at cmp
        exact both _ old (Nat.le_of_lt (Nat.compare_eq_gt.mp cmp))
      · rename_i ne
        have le : b.val ≤ s'.val[i].val := by
          rw [← cmp] at ne
          exact Nat.not_lt.mp fun lt => ne (Nat.compare_eq_gt.mpr lt)
        exact both _ (fun y my => (old y my).trans le) (le_refl _)
  · rename_i ge
    simp only [bind_ok]
    refine Gives.step fun r0 first => ?_
    obtain rfl := (show (_,_) = r0 by simpa using first)
    refine Gives.ret (show ∀ x ∈ s'.val, _ from fun x mx => ?_)
    obtain ⟨b,is,le⟩ := so x (by rw [List.take_of_length_le (by simpa using ge)]; exact mx)
    exact le.trans (by rw [show best = some b from is]; exact le_refl _)

#print axioms range_collected
#print axioms enumerated
#print axioms slice_sum
#print axioms slice_max
end bald_layout_bin_merge_dedup
