import LayoutAssignSectionOrder
import LoopRun
import FileIndices

/-! **The ranks of notes.** GNU ld puts an orphan note of a shared library where its first input stands among those of all output sections. For this `bald-layout-assign-section-order`
numbers the places of all inputs and `bald_layout_gnu_notes::input_ranks` keeps the smallest number of each output section. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator core.iter.adapters core.iter.adapters.flatten
open bald_layout_assign_section_order bald_layout_assign_section_order.bald_layout_merge_types bald_layout_assign_section_order.bald_layout_placement
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NoteRanks
variable {σ : Type} [Foreign σ]

/-! ## A run over the parts of a list -/

section
variable {I T J : Type} {it : Iterator I (Slice T)} {i : I} {ss : List (Slice T)}
  (worker : Iterator J T) (fn : core.ops.function.FnMut Unit (Slice T) J)

private abbrev flat (it : Iterator I (Slice T)) (worker : Iterator J T) (fn : core.ops.function.FnMut Unit (Slice T) J) :=
  IteratorFlatMap it (core.iter.traits.collect.IntoIterator.Blanket worker) fn

private theorem inner {o : Option I} {ys : List T} (after : (flat it worker fn).Yields ⟨o,(),none⟩ ys)
    {j : J} {xs : List T} (h : worker.Yields j xs) : (flat it worker fn).Yields ⟨o,(),some j⟩ (xs ++ ys) := by
  induction h with
  | @nil j k stop => exact after.same (FlatMap.skipEmpty _ _ fn _ _ j k stop)
  | @cons j k x xs step _ ih => exact .cons (FlatMap.yieldItem _ _ fn _ _ j k x step) ih

/-- Each iterator visits exactly the rows of its file, in order. -/
theorem flattened (call : ∀ s, ∃ j, fn.call_mut () s = ok (j,()) ∧ worker.Yields j s.val)
    (h : it.Yields i ss) : (flat it worker fn).Yields ⟨some i,(),none⟩ (ss.flatMap (·.val)) := by
  induction h with
  | @nil s t stop => exact .nil (FlatMap.finish _ _ fn s t () stop)
  | @cons s t x xs step _ ih =>
    rw [List.flatMap_cons]
    obtain ⟨j,run,rows⟩ := call x
    exact (inner worker fn ih rows).same (FlatMap.mapNext _ _ fn s t () () x j j step run rfl)
end

/-! ## The smallest number of each output section -/

/-- The first place of `k` in `xs`, counted from `c`, and the largest number if there is none. -/
def rank (xs : List OutputSectionId) (c k : Nat) : Nat := if k ∈ xs.map (·.val) then c + (xs.map (·.val)).idxOf k else Std.Usize.max

private theorem rank_nil (c k : Nat) : rank [] c k = Std.Usize.max := rfl

private theorem rank_cons (x : OutputSectionId) (xs : List OutputSectionId) (c k : Nat) (room : c + (x :: xs).length ≤ Std.Usize.max) :
    rank (x :: xs) c k = min (if k = x.val then c else Std.Usize.max) (rank xs (c+1) k) := by
  unfold rank
  by_cases h : k = x.val
  · subst h; simp at room ⊢; split <;> omega
  · by_cases m : k ∈ xs.map (·.val)
    · have b := List.idxOf_lt_length_of_mem m
      have ne : (x.val == k) = false := by simpa using fun e => h e.symm
      rw [ite_eq_left (by simpa [h] using m),ite_eq_left m,ite_eq_right h,List.map_cons,List.idxOf_cons,ne]
      simp at room b ⊢; omega
    · rw [ite_eq_right (by simpa [h] using m),ite_eq_right m,ite_eq_right h]; simp

private theorem rank_le (xs : List OutputSectionId) (c k : Nat) (room : c + xs.length ≤ Std.Usize.max) : rank xs c k ≤ Std.Usize.max := by
  unfold rank
  split
  · rename_i mem; have := List.idxOf_lt_length_of_mem mem; simp at this; omega
  · exact Nat.le_refl _

private theorem round {T : Type} {it : Iterator T OutputSectionId} {i : T} {xs : List OutputSectionId} (h : it.Yields i xs) (c : Std.Usize) (ranks : alloc.vec.Vec Std.Usize)
    (known : ∀ x ∈ xs, x.val < ranks.val.length) (room : c.val + xs.length ≤ Std.Usize.max) :
    ∃ v, bald_layout_gnu_notes.input_ranks_loop it ⟨i,c⟩ ranks = ok v ∧ v.val.length = ranks.val.length ∧
      ∀ k r, ranks.val[k]? = some r → ∃ s, v.val[k]? = some s ∧ s.val = min r.val (rank xs c.val k) := by
  unfold bald_layout_gnu_notes.input_ranks_loop
  induction h generalizing c ranks with
  | @nil s t stop =>
    refine ⟨ranks,?_,rfl,fun k r f => ⟨r,f,by rw [rank_nil]; scalar_tac⟩⟩
    rw [loop.eq_1]
    simp [bald_layout_gnu_notes.input_ranks_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,stop]
  | @cons s t x xs step _ ih =>
    have lt := known x (by simp)
    simp only [List.length_cons] at room
    obtain ⟨n,add,-,nv⟩ := LoopRun.up c (by omega)
    have ix : (UScalar.cast .Usize x : Std.Usize).val = x.val := by scalar_tac
    obtain ⟨r₀,read,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec ranks (UScalar.cast .Usize x) (by rw [ix]; exact lt))
    obtain ⟨⟨r₁,back⟩,put,-,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec ranks (UScalar.cast .Usize x) (by rw [ix]; exact lt))
    let w : alloc.vec.Vec Std.Usize := ranks.set (UScalar.cast .Usize x) (core.cmp.impls.OrdUsize.min r₀ c)
    have low : (core.cmp.impls.OrdUsize.min r₀ c).val = min r₀.val c.val := by
      unfold core.cmp.impls.OrdUsize.min; split <;> scalar_tac
    have body : bald_layout_gnu_notes.input_ranks_loop.body it ⟨s,c⟩ ranks = ok (cont (⟨t,n⟩,w)) := by
      simp [bald_layout_gnu_notes.input_ranks_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,step,add,OutputSectionId.index,lift,
        alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_mut_slice_index,read,put,w]
    have wv : w.val = ranks.val.set x.val (core.cmp.impls.OrdUsize.min r₀ c) := by simp [w,alloc.vec.Vec.set,ix]
    obtain ⟨v,run,len,all_⟩ := ih n w (fun y m => by rw [wv,List.length_set]; exact known y (by simp [m])) (by omega)
    refine ⟨v,?_,by rw [len,wv,List.length_set],fun k r f => ?_⟩
    · rw [loop.eq_1]; simp only [body,bind_ok]; exact run
    · rw [rank_cons x xs c.val k (by simpa using room)]
      by_cases e : k = x.val
      · subst e
        obtain ⟨q,g,m⟩ := all_ x.val _ (by rw [wv,List.getElem?_set_self lt])
        have : r₀ = r := by rw [is]; exact (List.getElem?_eq_some_iff.mp (by rw [ix]; exact f)).2
        refine ⟨q,g,?_⟩
        rw [m,low,nv,ite_eq_left rfl,this]; omega
      · obtain ⟨q,g,m⟩ := all_ k r (by rw [wv,List.getElem?_set_ne (fun h => e h.symm)]; exact f)
        refine ⟨q,g,?_⟩
        rw [m,nv,ite_eq_right e]
        have := rank_le xs (c.val+1) k (by omega)
        omega

/-! ## The places of the inputs -/

/-- The output section of an input. The number of a merged piece is the one of its table. -/
def target (merge : List (FragMap (σ := σ))) (p : Placement) : Option OutputSectionId :=
  if 2 < p.out_sec.val then some (~~~p.out_sec) else if p.out_sec.val = 2 then (merge[p.offset.val]?).map (·.outsec) else none

/-- What the earlier stages of the layout promise of the places: they name output sections and tables that exist. -/
structure Placed (count : Nat) (merge : List (FragMap (σ := σ))) (ps : List Placement) : Prop where
  tables : ∀ p ∈ ps, p.out_sec.val = 2 → p.offset.val < 2^32 ∧ p.offset.val < merge.length
  sections : ∀ p ∈ ps, ∀ id, target merge p = some id → id.val < count
  room : ps.length ≤ Std.Usize.max

/-- **`input_ranks` returns**, and gives each output section the number of its first input among all inputs that the output keeps. -/
theorem ranked (count : Std.Usize) (placements : Slice (Slice Placement)) (merge : Slice (FragMap (σ := σ)))
    (h : Placed count.val merge.val (placements.val.flatMap (·.val))) :
    ∃ v, input_ranks count placements merge = ok v ∧ v.val.length = count.val ∧
      ∀ k < count.val, ∃ r, v.val[k]? = some r ∧ r.val = rank ((placements.val.flatMap (·.val)).filterMap (target merge.val)) 0 k := by
  have outer := flattened (it := IteratorSliceIter (Slice Placement))
    (IteratorMap (IteratorRange core.iter.range.StepUsize) input_ranks.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizePlacement)
    input_ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared3PlacementsMapRangeUsizeclosure (fun s => by
      let d : Placement := ⟨0#u32,0#u64⟩
      have each := (FileIndices.all s).map input_ranks.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizePlacement s
        (fun i => s.val[i.val]?.getD d) (fun i mem => by
          simp [input_ranks.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizePlacement.call_mut,
            Placements.at,(FileIndices.pick s d i mem).1])
      have same : (FileIndices.indices s).map (fun i => s.val[i.val]?.getD d) = s.val := by
        simpa using FileIndices.selected s d (fun _ => true) (fun _ p => p)
      rw [same] at each
      exact ⟨_,by simp [input_ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared3PlacementsMapRangeUsizeclosure.call_mut,
        Placements.len,Iterator.map.default],each⟩) (Iterator.Yields.ofSlice placements 0)
  rw [List.drop_zero] at outer
  have picked := outer.filterMap (input_ranks.closure_1.Insts.CoreOpsFunctionFnMutTuplePlacementOptionOutputSectionId (σ := σ)) merge (target merge.val) fun p mem => by
    show input_ranks.closure_1.Insts.CoreOpsFunctionFnMutTuplePlacementOptionOutputSectionId.call_mut merge p = _
    unfold input_ranks.closure_1.Insts.CoreOpsFunctionFnMutTuplePlacementOptionOutputSectionId.call_mut target PlacementTarget.output_section
    have two : PlacementTarget.MERGE.val = 2 := by unfold PlacementTarget.MERGE; rfl
    by_cases big : 2 < p.out_sec.val
    · have : p.out_sec > PlacementTarget.MERGE := by show PlacementTarget.MERGE.val < p.out_sec.val; omega
      simp [this,big,lift,OutputSectionId.from_u32,core.option.Option.or_else]
    · have no : ¬ p.out_sec > PlacementTarget.MERGE := by show ¬ PlacementTarget.MERGE.val < p.out_sec.val; omega
      by_cases same : p.out_sec.val = 2
      · have is : p.out_sec = PlacementTarget.MERGE := UScalar.eq_of_val_eq (same.trans two.symm)
        obtain ⟨small,known⟩ := h.tables p mem same
        have narrow : (UScalar.cast .Usize p.offset : Std.Usize).val = p.offset.val := by
          have : (2^32 : Nat) ≤ 2 ^ UScalarTy.Usize.numBits := by scalar_tac
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
        have low : p.offset.val ≤ Std.U32.rMax := by have : Std.U32.rMax = 2^32 - 1 := by simp [Std.U32.rMax]
                                                     omega
        have low' : p.offset.val % 2 ^ System.Platform.numBits ≤ Std.U32.rMax := (Nat.mod_le _ _).trans low
        have index : (UScalar.cast .Usize (UScalar.cast .U32 (UScalar.cast .Usize p.offset)) : Std.Usize).val = p.offset.val := by scalar_tac
        have look := LoopRun.peek (v := merge) (i := UScalar.cast .Usize (UScalar.cast .U32 (UScalar.cast .Usize p.offset))) (by
          rw [index]; exact List.getElem?_eq_getElem known)
        simp [is,two,core.option.Option.or_else,input_ranks.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleOptionOutputSectionId.call_once,
          PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,MERGE_SEC,core.bool.Bool.then,
          input_ranks.closure_1.closure.closure.Insts.CoreOpsFunctionFnOnceTupleOutputSectionId.call_once,Placement.merge_map,MergeMapId.from_usize_unchecked,
          MergeMapId.index,lift,look,List.getElem?_eq_getElem known]
        -- With overflow checks, the number of the table is checked to be small.
        try simp [massert,low,low']
      · have isnt : p.out_sec ≠ PlacementTarget.MERGE := fun e => same ((congrArg UScalar.val e).trans two)
        simp [no,big,same,isnt,core.option.Option.or_else,input_ranks.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleOptionOutputSectionId.call_once,
          PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,MERGE_SEC,core.bool.Bool.then]
  obtain ⟨start,made,vals,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneUsize core.num.Usize.MAX count rfl)
  have size : start.val.length = count.val := by rw [vals,List.length_replicate]
  obtain ⟨v,run,len,all_⟩ := round picked 0#usize start (fun id mem => by
      obtain ⟨p,mp,e⟩ := List.mem_filterMap.mp mem
      rw [size]; exact h.sections p mp id e)
    (by have := h.room; have := List.length_filterMap_le (target merge.val) (placements.val.flatMap (·.val)); scalar_tac)
  refine ⟨v,?_,len.trans size,fun k lt => ?_⟩
  · unfold input_ranks bald_layout_gnu_notes.input_ranks
    simp only [core.slice.Slice.iter,Iterator.flat_map.default,Iterator.filter_map.default,Iterator.enumerate.default,made,bind_ok]
    exact run
  · obtain ⟨s,f,e⟩ := all_ k core.num.Usize.MAX (by rw [vals,List.getElem?_replicate,ite_eq_left lt])
    refine ⟨s,f,e.trans (Nat.min_eq_right ?_)⟩
    have := rank_le ((placements.val.flatMap (·.val)).filterMap (target merge.val)) 0 k (by
      have := h.room; have := List.length_filterMap_le (target merge.val) (placements.val.flatMap (·.val)); omega)
    scalar_tac

/-- So does the closure that an ordinary link hands to `arrange`. -/
theorem closure_ranked (count : Std.Usize) (placements : Slice (Slice Placement)) (merge : Slice (FragMap (σ := σ)))
    (h : Placed count.val merge.val (placements.val.flatMap (·.val))) :
    ∃ v, (ordinary.order.closure.Insts.CoreOpsFunctionFnOnceTupleVecUsize (σ := σ)).call_once (count,placements,merge) () = ok v :=
  let ⟨v,run,_⟩ := ranked count placements merge h
  ⟨v,run⟩

#print axioms ranked
#print axioms closure_ranked
end NoteRanks
