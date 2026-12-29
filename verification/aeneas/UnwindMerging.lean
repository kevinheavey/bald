import UnwindSort

/-! `merge` puts added entries among sorted ones as a stable sort would: a few by moving the entries after each one, many by
going through both lists. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open core.iter.traits.iterator core.iter.adapters.peekable
open UnwindMerge (Item Boundary key key_run Ordered whole whole_cons merged)
open UnwindFinish (step_eq)
open UnwindSort (Sorted)
namespace UnwindMerging

set_option linter.unusedSimpArgs false

theorem whole_nil (kept : List Item) : whole kept [] = kept := by
  induction kept with
  | nil => rfl
  | cons e kept ih => rw [whole_cons]; simp [ih]

/-- The last added entry goes after the kept ones up to its key. -/
theorem whole_last {x : Item} {after : List Item} (high : ∀ e ∈ after, key x < key e) : ∀ (before added : List Item),
    (∀ e ∈ before, key e ≤ key x) → (∀ a ∈ added, key a ≤ key x) →
    whole (before ++ after) (added ++ [x]) = whole before added ++ x :: after
  | [], added, _, low => by
    cases after with
    | nil => simp [whole,merged]
    | cons e after =>
      have all : ∀ a ∈ added ++ [x], key a < key e := fun a mem => by
        have := high e (by simp)
        rcases List.mem_append.mp mem with mem | mem
        · have := low a mem; omega
        · rw [List.mem_singleton.mp mem]; exact this
      have take : (added ++ [x]).takeWhile (fun a => key a < key e) = added ++ [x] := by
        have := List.takeWhile_append_of_pos (p := fun a => decide (key a < key e)) (l₂ := []) (by simpa using all : ∀ a ∈ added ++ [x], _)
        simpa using this
      rw [List.nil_append,whole_cons,take,show (added ++ [x]).dropWhile (fun a => key a < key e) = [] by
        have := List.dropWhile_append_of_pos (p := fun a => decide (key a < key e)) (l₂ := []) (by simpa using all : ∀ a ∈ added ++ [x], _)
        simpa using this,whole_nil]
      simp [whole,merged]
  | e :: before, added, le, low => by
    have here := le e (by simp)
    have take : (added ++ [x]).takeWhile (fun a => key a < key e) = added.takeWhile fun a => key a < key e := by
      rw [List.takeWhile_append]
      split
      · rw [List.takeWhile_cons_of_neg (by simp; omega)]; simp
        next all => exact ((List.takeWhile_prefix _).eq_of_length all).symm
      · rfl
    have drop : (added ++ [x]).dropWhile (fun a => key a < key e) = added.dropWhile (fun a => key a < key e) ++ [x] := by
      rw [List.dropWhile_append]
      split
      · next none =>
        rw [List.dropWhile_cons_of_neg (by simp; omega),List.isEmpty_iff.mp none]; rfl
      · rfl
    rw [List.cons_append,whole_cons,whole_cons,take,drop,whole_last high before _ (fun a m => le a (by simp [m]))
      (fun a m => low a ((List.dropWhile_sublist _).subset m))]
    simp

/-- The kept entries up to a key come first. -/
theorem cut (k : Nat) : ∀ {l : List Item}, Ordered l → ∃ n ≤ l.length, ∀ i (hi : i < l.length), key l[i] ≤ k ↔ i < n
  | [], _ => ⟨0,by simp,by simp⟩
  | e :: l, h => by
    have ⟨before,rest⟩ := List.pairwise_cons.mp h
    by_cases le : key e ≤ k
    · obtain ⟨n,small,is⟩ := cut k rest
      refine ⟨n+1,by simpa using small,fun i hi => ?_⟩
      cases i with
      | zero => simpa using le
      | succ i => simpa using is i (by simpa using hi)
    · refine ⟨0,by simp,fun i hi => ?_⟩
      simp only [Nat.not_lt_zero,iff_false]
      cases i with
      | zero => simpa using le
      | succ i =>
        have := before (l[i]'(by simpa using hi)) (List.getElem_mem _)
        simp only [List.getElem_cons_succ]; omega

/-- Make room for `i` entries and one more before entry `n`, and put that one at the end of the room. -/
theorem shifted {B seg : List Item} {n e i : Nat} {x : Item} (order : n ≤ e) (room : e+i+1 ≤ B.length) (is : seg = (B.take e).drop n) :
    let C := (B.setSlice! (n+i+1) seg).set (n+i) x
    C.length = B.length ∧ C.take n = B.take n ∧ C.drop (n+i) = x :: (seg ++ B.drop (e+i+1)) := by
  have len : seg.length = e-n := by rw [is,List.length_drop,List.length_take]; omega
  have whole : B.setSlice! (n+i+1) seg = B.take (n+i+1) ++ (seg ++ B.drop (e+i+1)) := by
    simp only [List.setSlice!,len]
    rw [show min (e-n) (B.length-(n+i+1)) = e-n by omega,List.take_of_length_le (l := seg) (by omega),show n+i+1+(e-n) = e+i+1 by omega,List.append_assoc]
  have front : (B.take (n+i+1)).set (n+i) x = B.take (n+i) ++ [x] := by
    rw [List.take_succ_eq_append_getElem (by omega),List.set_append_right _ _ (by simp),List.length_take,Nat.min_eq_left (by omega)]
    simp
  intro C
  have all : C = B.take (n+i) ++ (x :: (seg ++ B.drop (e+i+1))) := by
    change (B.setSlice! (n+i+1) seg).set (n+i) x = _
    rw [whole,List.set_append_left _ _ (by simp; omega),front]; simp
  have short : (B.take (n+i)).length = n+i := by simp; omega
  refine ⟨?_,?_,?_⟩
  · rw [all]; simp only [List.length_append,List.length_cons,short,len,List.length_drop]; omega
  · rw [all,List.take_append_of_le_length (by omega),List.take_take,Nat.min_eq_left (by omega)]
  · rw [all,List.drop_append,short,List.drop_eq_nil_of_le (by omega)]; simp

/-- What is left to do of `whole kept added`, when the entries from `done_` on are in place. -/
theorem moves {kept added : List Item} (hk : Ordered kept) (ha : Ordered added) : ∀ (i : Nat) (left buffer : alloc.vec.Vec Item) (e : Std.Usize),
    i ≤ added.length → left.val = added.take i → e.val ≤ kept.length → buffer.val.length = kept.length+added.length →
    buffer.val.take e.val = kept.take e.val →
    whole kept added = whole (kept.take e.val) (added.take i) ++ buffer.val.drop (e.val+i) → e.val+i ≤ buffer.val.length →
      ∃ out, merge_loop left buffer e = ok out ∧ out.val = whole kept added := by
  intro i
  induction i with
  | zero =>
    intro left buffer e _ is le size front rest _
    refine ⟨buffer,LoopRounds.last ?_,?_⟩
    · simp only [merge_loop.body,alloc.vec.Vec.pop_empty left (by simpa using is),step_eq,bind_ok,uncurry]
    · rw [rest,List.take_zero,whole_nil,← front,Nat.add_zero,List.take_append_drop]
  | succ i ih =>
    intro left buffer e few is le size front rest room
    have lt : i < added.length := by omega
    have is : left.val = added.take i ++ [added[i]] := by rw [is,List.take_succ_eq_append_getElem lt]
    have top : buffer.val.length ≤ Std.Usize.max := buffer.property
    let left' : alloc.vec.Vec Item := .from (added.take i) (by simp; omega)
    have pop : alloc.vec.Vec.pop left = ok (some added[i],left') := by
      unfold alloc.vec.Vec.pop
      congr 2
      · rw [is,List.getLast?_append]; rfl
      · exact alloc.vec.Vec.ext _ _ (by simp only [alloc.vec.Vec.from_val,left',is,List.dropLast_concat])
    have isl : left'.val = added.take i := by simp [left']
    obtain ⟨w,keyed,isw⟩ := key_run added[i]
    have ordered : Ordered (kept.take e.val) := List.Pairwise.sublist (List.take_sublist _ _) hk
    obtain ⟨n,small,parts⟩ := cut (key added[i]) ordered
    have small : n ≤ e.val := by rw [List.length_take] at small; omega
    obtain ⟨s,slice,iss⟩ : ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Item) buffer ⟨e⟩ = ok s ∧ s.val = kept.take e.val := by
      refine ⟨.from (buffer.val.take e.val) (by simp),?_,by simpa using front⟩
      simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index]
      exact ite_eq_left (show e.val ≤ buffer.val.length by omega)
    obtain ⟨at_,point,isa⟩ := Straight.result (core.slice.Slice.partition_point.spec
      merge.closure.Insts.CoreOpsFunctionFnMutTupleShared2UnwindEntryBool s w n (by rw [iss]; simp only [List.length_take]; omega) fun j hj => by
        have hj' : j < (kept.take e.val).length := by rw [← iss]; exact hj
        obtain ⟨v,ran,isv⟩ := key_run s.val[j]
        have same : s.val[j] = (kept.take e.val)[j] := by simp only [iss]
        have : v ≤ w ↔ j < n := by
          rw [← parts j hj',← same,← isv,← isw]; rfl
        change merge.closure.Insts.CoreOpsFunctionFnMutTupleShared2UnwindEntryBool.call_mut w s.val[j] = _
        simp only [merge.closure.Insts.CoreOpsFunctionFnMutTupleShared2UnwindEntryBool.call_mut,ran,step_eq,bind_ok,uncurry,decide_eq_decide.mpr this])
    obtain ⟨i1,add1,wrap1,is1⟩ := Straight.plusSize at_ left'.len (by simp [isl]; omega)
    have is1 : i1.val = n+i := by rw [is1,isa]; simp [isl]; omega
    obtain ⟨i2,add2,wrap2,is2⟩ := Straight.plusSize i1 1#usize (by simp; omega)
    have is2 : i2.val = n+i+1 := by rw [is2,is1]; rfl
    let seg := (buffer.val.take e.val).drop n
    have segment : seg.length = e.val-n := by simp [seg]; omega
    obtain ⟨long,first,later⟩ := shifted (B := buffer.val) (seg := seg) (n := n) (e := e.val) (i := i) (x := added[i]) small (by omega) rfl
    let moved : alloc.vec.Vec Item := .from (buffer.val.setSlice! (n+i+1) seg) (by simp)
    have copy : core.slice.Slice.copy_within (core.ops.range.BoundsRange Std.Usize) bald_macho_unwind_table.UnwindEntry.Insts.CoreMarkerCopy
        buffer.slice ⟨at_,e⟩ i2 = ok moved.slice := by
      simp only [core.slice.Slice.copy_within,core.ops.range.BoundsRange,core.ops.range.BoundsRange.start_bound,core.ops.range.BoundsRange.end_bound,
        step_eq,bind_ok]
      have fits : at_.val ≤ e.val ∧ e.val ≤ buffer.slice.val.length ∧ i2.val+(e.val-at_.val) ≤ buffer.slice.val.length := by
        rw [isa,is2]; exact ⟨small,by change e.val ≤ buffer.val.length; omega,by change _ ≤ buffer.val.length; omega⟩
      refine (ite_eq_left fits).trans ?_
      congr 1
      refine Slice.ext _ _ ?_
      simp only [Slice.from_val,isa,is2]
      exact (alloc.vec.Vec.from_val _ _).symm
    have placed : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Item) moved i1 =
        ok (moved.val[i1.val]'(by simp [moved]; omega),moved.set i1) := by
      have inside : i1.val < moved.val.length := by simp [moved]; omega
      obtain ⟨y,run,isy⟩ := Straight.result (alloc.vec.Vec.index_usize_spec moved i1 inside)
      rw [alloc.vec.Vec.index_mut_slice_index]
      simp only [alloc.vec.Vec.index_mut_usize,run,step_eq,bind_ok,isy]
    obtain ⟨out,run,done_⟩ := ih left' (moved.set i1 added[i]) at_ (by omega) isl (by omega)
      (by simp only [alloc.vec.Vec.set_val_eq,moved,alloc.vec.Vec.from_val,is1]; exact long.trans size)
      (by
        simp only [alloc.vec.Vec.set_val_eq,moved,alloc.vec.Vec.from_val,is1,isa]
        refine first.trans ?_
        have := congrArg (List.take n) front
        simpa [List.take_take,Nat.min_eq_left small] using this)
      (by
        simp only [alloc.vec.Vec.set_val_eq,moved,alloc.vec.Vec.from_val,is1,isa]
        rw [later,rest]
        have split : kept.take e.val = kept.take n ++ seg := by
          rw [← front]; simp only [seg]
          conv => lhs; rw [← List.take_append_drop n (buffer.val.take e.val)]
          rw [List.take_take,Nat.min_eq_left small]
          congr 1
          have := congrArg (List.take n) front
          simpa [List.take_take,Nat.min_eq_left small] using this
        rw [split,List.take_succ_eq_append_getElem lt,whole_last]
        · simp [Nat.add_assoc]
        · intro y mem
          have is : seg = (kept.take e.val).drop n := by simp only [seg,front]
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
          simp only [is,List.getElem_drop]
          have hj' : n+j < (kept.take e.val).length := by rw [is,List.length_drop] at hj; omega
          have := (parts (n+j) hj').not.mpr (by omega)
          omega
        · intro y mem
          have mem : y ∈ (kept.take e.val).take n := by rw [List.take_take,Nat.min_eq_left small]; exact mem
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
          rw [List.getElem_take]
          exact (parts j (by rw [List.length_take] at hj; omega)).mpr (by rw [List.length_take] at hj; omega)
        · intro y mem
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
          rw [List.getElem_take]
          rw [List.length_take] at hj
          exact List.pairwise_iff_getElem.mp ha j i (by omega) lt (by omega))
      (by simp only [alloc.vec.Vec.set_val_eq,moved,alloc.vec.Vec.from_val,is1,isa]; rw [long]; omega)
    refine ⟨out,(LoopRounds.more ?_).trans run,done_⟩
    simp only [merge_loop.body,pop,keyed,slice,point,add1,wrap1,add2,wrap2,lift,step_eq,bind_ok,uncurry,alloc.vec.Vec.deref_mut,copy]
    refine (Straight.pass placed _).trans ?_
    rfl

/-- What the sink of `merge_prefix` collects. -/
theorem collected : ∀ (es : List Item) (out : alloc.vec.Vec Item), out.val.length+es.length ≤ Std.Usize.max →
    ∃ all, UnwindMerge.send merge.closure_1.Insts.CoreOpsFunctionFnMutTupleUnwindEntryTuple out es = ok all ∧ all.val = out.val ++ es
  | [], out, _ => ⟨out,rfl,by simp⟩
  | e :: es, out, room => by
    simp only [List.length_cons] at room
    obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec out e (by omega))
    obtain ⟨all,run,is⟩ := collected es v (by rw [isv]; simp; omega)
    refine ⟨all,?_,by rw [is,isv]; simp⟩
    rw [UnwindMerge.send]
    have call : core.ops.function.FnMut.call_mut merge.closure_1.Insts.CoreOpsFunctionFnMutTupleUnwindEntryTuple out e = ok ((),v) := by
      change core.ops.function.FnMut.dropBackUnit _ _ _ = _
      simp only [core.ops.function.FnMut.dropBackUnit,merge.closure_1.Insts.CoreOpsFunctionFnMutTupleUnwindEntryTuple.call_mut,push,step_eq,bind_ok,uncurry]
    exact (Straight.pass call _).trans run

/-- **`merge`** leaves the entries of both lists as a stable sort of the added ones after the kept ones would. -/
theorem merge_run (par : bald_par.Par) (kept added : alloc.vec.Vec Item) (hk : Ordered kept.val)
    (room : kept.val.length+added.val.length ≤ Std.Usize.max) :
    ∃ l out, Sorted added.val l ∧ merge par kept added = ok out ∧ out.val = whole kept.val l := by
  obtain ⟨l,sort,sorted⟩ := UnwindSort.sorted_run par added
  have few := sorted.few
  by_cases none : added.val = []
  · refine ⟨[],kept,?_,?_,(whole_nil _).symm⟩
    · rw [none]; exact ⟨Nat.le_refl _,List.Pairwise.nil,by simp,fun _ => rfl⟩
    · unfold merge
      simp [alloc.vec.Vec.is_empty,none]
  refine ⟨l.val,?_⟩
  have some_ : alloc.vec.Vec.is_empty added = ok false := by simp [alloc.vec.Vec.is_empty,none]
  have nonempty : l.val ≠ [] := by
    obtain ⟨a,rest,is⟩ := List.exists_cons_of_ne_nil none
    intro empty
    have := sorted.leads (key a)
    rw [empty,is] at this
    simp at this
  obtain ⟨q,div,isq⟩ := UScalar.div_spec kept.len (y := 32#usize) (by decide)
  obtain ⟨n,add,wrap,isn⟩ := Straight.plusSize kept.len l.len (by change kept.val.length+l.val.length ≤ _; omega)
  have isn : n.val = kept.val.length+l.val.length := isn
  unfold merge
  simp only [some_,sort,div,step_eq,bind_ok,Bool.false_eq_true,ite_false]
  split
  · obtain ⟨a,first,_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec l 0#usize (List.length_pos_iff.mpr nonempty))
    obtain ⟨grown,resize,isg⟩ := Straight.result (alloc.vec.Vec.resize_spec bald_macho_unwind_table.UnwindEntry.Insts.CoreCloneClone kept n a rfl)
    have isg : grown.val = kept.val ++ List.replicate l.val.length a := by
      rw [isg]; simp only [List.resize,isn]
      rw [ite_eq_left (Nat.zero_le _),List.take_of_length_le (by omega)]; congr 2; omega
    obtain ⟨out,run,is⟩ := moves hk sorted.ordered l.val.length l grown kept.len (Nat.le_refl _) (by simp) (Nat.le_refl _)
      (by rw [isg]; simp) (by rw [isg]; simp) (by rw [isg]; simp) (by rw [isg]; simp)
    refine ⟨out,sorted,?_,is⟩
    simp only [add,wrap,lift,step_eq,bind_ok,alloc.vec.Vec.index_slice_index]
    refine (Straight.pass first _).trans ((Straight.pass resize _).trans run)
  · have total : ((merged kept.val l.val).1 ++ (merged kept.val l.val).2).length = kept.val.length+l.val.length := by
      have := (UnwindMerge.complete kept.val l.val).length_eq
      simpa [whole] using this
    have total' := total
    rw [List.length_append] at total'
    obtain ⟨t,left,run⟩ := UnwindMerge.prefix_run (core.iter.traits.collect.IntoIteratorVec Item) (core.iter.traits.iterator.IteratorVecIntoIter Item)
      merge.closure_1.Insts.CoreOpsFunctionFnMutTupleUnwindEntryTuple kept kept rfl ⟨l,.none⟩ kept.val l.val
      (core.iter.traits.iterator.Iterator.Yields.ofVec kept) (core.iter.traits.iterator.Iterator.Yields.ofVec l).peekable
    obtain ⟨front,sent,isf⟩ := collected (merged kept.val l.val).1 (alloc.vec.Vec.with_capacity Item n) (by
      simp [alloc.vec.Vec.with_capacity]; omega)
    have isf : front.val = (merged kept.val l.val).1 := by simpa [alloc.vec.Vec.with_capacity] using isf
    have extended := alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket
      (core.iter.traits.iterator.IteratorPeekable (core.iter.traits.iterator.IteratorVecIntoIter Item))) front t rfl left
      (by rw [isf,total]; omega)
    refine ⟨.from (front.val ++ (merged kept.val l.val).2) (by rw [isf,total]; omega),sorted,?_,by
      rw [alloc.vec.Vec.from_val,isf]; rfl⟩
    simp only [add,wrap,lift,step_eq,bind_ok]
    refine (Straight.pass (x := l) rfl _).trans ((Straight.pass (x := (⟨l,.none⟩ : Peekable _ Item)) rfl _).trans ?_)
    have merged_ := (run (alloc.vec.Vec.with_capacity Item n)).trans (Straight.pass sent _)
    exact (Straight.pass merged_ _).trans extended

#print axioms whole_last
#print axioms cut
#print axioms merge_run
end UnwindMerging
