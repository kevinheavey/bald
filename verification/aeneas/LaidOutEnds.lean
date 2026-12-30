import LaidOut

/-! Both functions of `LaidOut` succeed if `offsets::assign` does. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
open core.iter.traits.iterator (Iterator)
open bald_par (each)
namespace LaidOutEnds
open StoredOffsets (Id)
open StoredRows (Table offset)
open LaidOut (zipped reads)
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

private theorem whole {α : Type} (s : Slice α) : alloc.vec.Vec.deref ⟨s⟩ = s := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref]
  rfl

private theorem fsts {α β : Type} : ∀ (xs : List α) (ys : List β), ((xs.zip ys).map Prod.fst).Sublist xs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simpa using fsts xs ys

/-- `store` finds the row of each input. -/
theorem store_ends {I : Type} {it : Iterator I (Id × Std.U64)} {i : I} {rows : Table} {inputs : List Id} {offsets : List (Std.U64 × Std.U64)}
    (once : inputs.Nodup) (known : ∀ i ∈ inputs, offset rows i ≠ none) (h : it.Yields i ((inputs.zip offsets).map fun e => (e.1,e.2.1))) :
    ∃ new, store SliceSlicePlacement.Insts.Bald_layout_bin_orderRows it rows i = ok new := by
  have fst : ((inputs.zip offsets).map fun e => (e.1,e.2.1)).map Prod.fst = (inputs.zip offsets).map Prod.fst := by rw [List.map_map]; rfl
  obtain ⟨new,run,-⟩ := StoredRows.rows_exact (reads h) rows (by rw [fst]; exact once.sublist (fsts _ _)) fun e me => by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    exact known _ (List.of_mem_zip mz).1
  exact ⟨new,run⟩

/-- **`lay_out` ends.** `g` is what the function reads of an input. -/
theorem lay_out_ends {files : Slice bald_input_types.ObjectFile} {deletions : bald_layout_placement.Deletions} {rows : Table}
    {old : bald_layout_merge_types.OutputSection} {inputs : Slice Id} (once : inputs.val.Nodup) (known : ∀ i ∈ inputs.val, offset rows i ≠ none)
    {g : Id → Std.U64 × Std.U64} (gives : ∀ i ∈ inputs.val, input_geometry files deletions i none = ok (g i))
    (packs : ∀ s : Slice (Std.U64 × Std.U64), s.val = inputs.val.map g → ∃ size new, bald_arithmetic.offsets.assign s = ok (.Ok size,new)) :
    ∃ new out, lay_out files deletions rows old inputs = ok (.Ok (),new,out) := by
  have items := (Iterator.Yields.ofSlice inputs 0).map lay_out.closure.Insts.CoreOpsFunctionFnMutTupleShared7InputSectionIdPairU64U64 (files,deletions) g
    fun i m => by show (input_geometry files deletions i none >>= fun p => ok (p,_)) = _; rw [gives i (List.mem_of_mem_drop m)]; simp
  obtain ⟨geometry,made,is⟩ := items.collect (by simp)
  rw [List.drop_zero] at is
  obtain ⟨size,s,pack⟩ := packs (alloc.vec.Vec.deref_mut geometry).1 is
  obtain ⟨new,wrote⟩ := store_ends once known
    ((zipped (Iterator.Yields.ofSlice inputs 0) (Iterator.Yields.ofSlice s 0)).map
      lay_out.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared7InputSectionIdShared8PairU64U64PairInputSectionIdU64 () (fun e => (e.1,e.2.1)) fun _ _ => rfl)
  refine ⟨new,{old with size := size},?_⟩
  have pack' : assign (alloc.vec.Vec.deref_mut geometry).1 old.name = ok (.Ok size,s) := by simp [assign,pack,core.result.Result.map_err]
  unfold lay_out
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok,made,lift,uncurry,pack',
    core.result.Result.Insts.CoreOpsTry.branch,core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,alloc.vec.IntoIteratorSharedVec.into_iter,whole]
  rw [show ((alloc.vec.Vec.deref_mut geometry).2 s).deref = s from whole s]
  exact (Straight.pass wrote _).trans rfl

/-- **So does `lay_out_reordered`.** -/
theorem lay_out_reordered_ends {par : bald_par.Par} {files : Slice bald_input_types.ObjectFile} {deletions : bald_layout_placement.Deletions}
    {rows : Table} {old : bald_layout_merge_types.OutputSection} {inputs : Slice (Std.U64 × Id)} {incremental : Bool}
    (once : (inputs.val.map Prod.snd).Nodup) (known : ∀ i ∈ inputs.val.map Prod.snd, offset rows i ≠ none)
    {g : Id → Std.U64 × Std.U64} (gives : ∀ i ∈ inputs.val.map Prod.snd, input_geometry files deletions i (if incremental then some old.name else none) = ok (g i))
    (packs : ∀ s : Slice (Std.U64 × Std.U64), s.val = (inputs.val.map Prod.snd).map g → ∃ size new, bald_arithmetic.offsets.assign s = ok (.Ok size,new)) :
    ∃ new out, lay_out_reordered par files deletions rows old inputs incremental = ok (.Ok (),new,out) := by
  have slots : core.bool.Bool.then_some incremental old.name = ok (if incremental then some old.name else none) := by cases incremental <;> rfl
  have read : each ((fun i => input_geometry files deletions i (if incremental then some old.name else none)) ∘ Prod.snd) inputs.val = ok (inputs.val.map fun e => g e.2) :=
    ParLaws.each_pure _ (fun e => g e.2) inputs.val fun e m => gives e.2 (List.mem_map_of_mem m)
  have items := ParLaws.gives_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
    (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Std.U64 × Id))) (i := ⟨⟨par,inputs⟩⟩)
    lay_out_reordered.closure.Insts.CoreOpsFunctionFnTupleShared8PairU64InputSectionIdPairU64U64 (files,deletions,if incremental then some old.name else none)
    (ParLaws.gives_iter par inputs) read
  obtain ⟨geometry,made,is⟩ := ParLaws.collect_ok items (by simp)
  obtain ⟨size,s,pack⟩ := packs (alloc.vec.Vec.deref_mut geometry).1 (is.trans (by simp))
  have pairs := (zipped (Iterator.Yields.ofSlice inputs 0) (Iterator.Yields.ofSlice s 0)).map
      lay_out_reordered.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared8PairU64InputSectionIdShared9PairU64U64PairInputSectionIdU64 ()
      (fun e => (e.1.2,e.2.1)) fun _ _ => rfl
  obtain ⟨new,wrote⟩ := store_ends (offsets := s.val) once known (by
    rw [List.drop_zero,List.drop_zero] at pairs
    rw [List.zip_map_left,List.map_map]
    exact pairs)
  refine ⟨new,{old with size := size},?_⟩
  have pack' : assign (alloc.vec.Vec.deref_mut geometry).1 old.name = ok (.Ok size,s) := by simp [assign,pack,core.result.Result.map_err]
  unfold lay_out_reordered
  simp only [slots,bald_par.Par.iter,rayon.iter.IndexedParallelIterator.with_min_len.default,rayon.iter.ParallelIterator.map.default,bind_ok]
  refine (Straight.pass (x := (⟨par,inputs⟩ : rayon.slice.Iter (Std.U64 × Id))) rfl _).trans ?_
  refine (Straight.pass made _).trans ?_
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok,lift,uncurry,pack',
    core.result.Result.Insts.CoreOpsTry.branch,core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,alloc.vec.IntoIteratorSharedVec.into_iter,whole]
  rw [show ((alloc.vec.Vec.deref_mut geometry).2 s).deref = s from whole s]
  exact (Straight.pass wrote _).trans rfl

#print axioms lay_out_ends
#print axioms lay_out_reordered_ends

end LaidOutEnds
