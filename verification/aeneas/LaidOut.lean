import LinkedSort
import StoredRows
import Straight

/-! The two functions that give the inputs of an output section their offsets after a sort. Each reads how far an input advances the
section, packs the inputs in their new order, and stores the offsets in the rows of these inputs. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
open core.iter.traits.iterator (Iterator)
open bald_par (each)
namespace LaidOut
open StoredOffsets (Id)
open StoredRows (Table offset)
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

theorem first {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- If a mapped iterator is collected, the closure returned for each item. -/
theorem collected {I F T U : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T U} {f : F} {g : T → Result U}
    (call : ∀ x, fn.call_mut f x = g x >>= fun y => ok (y,f)) {i : I} {xs : List T} (h : it.Yields i xs) : ∀ {acc l : List U},
    alloc.vec.FromIteratorVec.iterToList (core.iter.traits.iterator.IteratorMap it fn) ⟨i,f⟩ acc = ok l →
    ∃ ys, each g xs = ok ys ∧ l = acc.reverse ++ ys := by
  induction h with
  | nil stop =>
    intro acc l run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    simp [core.iter.adapters.map.Map.next,stop] at run
    exact ⟨[],rfl,by simp [run]⟩
  | @cons s t x xs step _ ih =>
    intro acc l run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,step,bind_ok,uncurry,call] at run
    obtain ⟨p,mapped,run⟩ := first run
    obtain ⟨q,called,mapped⟩ := first mapped
    obtain ⟨y,gave,called⟩ := first called
    cases (by simpa using called : _ = q)
    cases (by simpa using mapped : _ = p)
    obtain ⟨ys,all,is⟩ := ih run
    exact ⟨y :: ys,by simp only [each,gave,all,bind_ok],by simp [is]⟩

/-- The vector has what the closure returned. -/
theorem collected_vec {I F T U : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T U} {f : F} {g : T → Result U}
    (call : ∀ x, fn.call_mut f x = g x >>= fun y => ok (y,f)) {i : I} {xs : List T} (h : it.Yields i xs) {v : alloc.vec.Vec U}
    (run : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap it fn)
      (core.iter.traits.collect.FromIteratorVec U) ⟨i,f⟩ = ok v) : each g xs = ok v.val := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at run
  obtain ⟨l,made,run⟩ := first run
  obtain ⟨ys,all,is⟩ := collected call h made
  split at run
  · cases (by simpa using run : _ = v)
    rw [all]; simp [is]
  · simp at run

/-- Two iterators side by side. -/
theorem zipped {A B X Y : Type} {a : Iterator A X} {b : Iterator B Y} {i : A} {j : B} {xs : List X} {ys : List Y}
    (h : a.Yields i xs) (g : b.Yields j ys) :
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair a b).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction h generalizing j ys with
  | @nil s t stop =>
    refine .nil (t := ⟨t,j⟩) ?_
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop]
  | @cons s t x xs step _ ih =>
    cases g with
    | @nil _ v stop =>
      refine .nil (t := ⟨t,v⟩) ?_
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,stop]
    | @cons _ v y ys next rest =>
      refine .cons (t := ⟨t,v⟩) ?_ (ih rest)
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,next]

theorem reads {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) : IteratorStream.Reads it.next i xs := by
  induction h with
  | nil stop => exact .nil stop
  | cons step _ ih => exact .cons step ih

theorem each_length {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → ys.length = xs.length
  | [], ys, run => by simp only [each,ok.injEq] at run; simp [← run]
  | x :: xs, ys, run => by
    simp only [each] at run
    obtain ⟨y,_,run⟩ := first run
    obtain ⟨zs,more,run⟩ := first run
    cases (by simpa using run : _ = ys)
    simp [each_length more]

theorem each_mapped {α β γ : Type} (f : β → Result γ) (g : α → β) : ∀ xs : List α, each (f ∘ g) xs = each f (xs.map g)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons,each,Function.comp_apply,each_mapped f g xs]

/-- What both functions do with the inputs in their new order. `read` is how far an input advances the section, and its alignment. -/
structure Placed (read : Id → Result (Std.U64 × Std.U64)) (rows new : Table) (old out : bald_layout_merge_types.OutputSection) (inputs : List Id) : Prop where
  /-- `offsets::assign` packs the inputs in this order. -/
  packs : ∃ (geometry offsets : Slice (Std.U64 × Std.U64)) (size : Std.U64), each read inputs = ok geometry.val ∧
    bald_arithmetic.offsets.assign geometry = ok (.Ok size,offsets) ∧ out = {old with size := size} ∧
    (offsets.val.length = inputs.length → ∀ (n : Nat) i x, inputs[n]? = some i → offsets.val[n]? = some x → offset new i = some x.1) ∧
    ∀ i, i ∉ inputs → offset new i = offset rows i

private theorem whole {α : Type} (s : Slice α) : alloc.vec.Vec.deref ⟨s⟩ = s := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref]
  rfl

theorem assign_ok {geometry s : Slice (Std.U64 × Std.U64)} {called : Slice Std.U8} {size : Std.U64} (run : assign geometry called = ok (.Ok size,s)) :
    bald_arithmetic.offsets.assign geometry = ok (.Ok size,s) := by
  unfold assign at run
  obtain ⟨⟨r,g⟩,inner,run⟩ := first run
  simp only [uncurry] at run
  obtain ⟨r1,mapped,run⟩ := first run
  cases r with
  | Ok n =>
    simp only [core.result.Result.map_err,ok.injEq] at mapped
    subst mapped
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact inner
  | Err e =>
    simp only [core.result.Result.map_err] at mapped
    obtain ⟨_,_,mapped⟩ := first mapped
    simp only [ok.injEq] at mapped
    subst mapped
    simp at run

private theorem fsts {α β : Type} : ∀ (xs : List α) (ys : List β), ((xs.zip ys).map Prod.fst).Sublist xs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simpa using fsts xs ys

/-- The end of both functions: `store` pairs the inputs with the offsets. -/
theorem stored {I : Type} {it : Iterator I (Id × Std.U64)} {i : I} {read} {rows new : Table} {old : bald_layout_merge_types.OutputSection}
    {inputs : List Id} {geometry offsets : Slice (Std.U64 × Std.U64)} {size : Std.U64} (once : inputs.Nodup) (known : ∀ i ∈ inputs, offset rows i ≠ none)
    (each_ : each read inputs = ok geometry.val) (packs : bald_arithmetic.offsets.assign geometry = ok (.Ok size,offsets))
    (h : it.Yields i ((inputs.zip offsets.val).map fun e => (e.1,e.2.1)))
    (run : store SliceSlicePlacement.Insts.Bald_layout_bin_orderRows it rows i = ok new) : Placed read rows new old {old with size := size} inputs := by
  have fst : ((inputs.zip offsets.val).map fun e => (e.1,e.2.1)).map Prod.fst = (inputs.zip offsets.val).map Prod.fst := by rw [List.map_map]; rfl
  have sub : ((inputs.zip offsets.val).map Prod.fst).Sublist inputs := fsts _ _
  obtain ⟨new',run',has,keeps⟩ := StoredRows.rows_exact (reads h) rows (by rw [fst]; exact once.sublist sub) fun e me => by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    exact known _ (List.of_mem_zip mz).1
  cases (by simpa using run.symm.trans run' : new = new')
  refine ⟨geometry,offsets,size,each_,packs,rfl,fun _ n i x a b => ?_,fun i no => keeps i fun m => no (sub.subset (by rwa [fst] at m))⟩
  exact has (i,x.1) (List.mem_map.mpr ⟨(i,x),List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨a,b⟩),rfl⟩)

/-- **`lay_out`** gives every input of the list the offset that packing in this order gives it. -/
theorem lay_out_exact {files : Slice bald_input_types.ObjectFile} {deletions : bald_layout_placement.Deletions} {rows new : Table}
    {old out : bald_layout_merge_types.OutputSection} {inputs : Slice Id} (once : inputs.val.Nodup) (known : ∀ i ∈ inputs.val, offset rows i ≠ none)
    (run : lay_out files deletions rows old inputs = ok (.Ok (),new,out)) :
    Placed (fun i => input_geometry files deletions i none) rows new old out inputs.val := by
  unfold lay_out at run
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok] at run
  obtain ⟨geometry,made,run⟩ := first run
  have each_ := collected_vec (g := fun i => input_geometry files deletions i none) (fun _ => rfl)
    (Iterator.Yields.ofSlice inputs 0) made
  rw [List.drop_zero] at each_
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut] at run
  obtain ⟨⟨r,s⟩,packs,run⟩ := first run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok size =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default] at run
    obtain ⟨cf,went,run⟩ := first run
    have went : ok (core.ops.control_flow.ControlFlow.Continue size) = ok cf := went
    cases (by simpa using went : _ = cf)
    obtain ⟨z,made,run⟩ := first run
    simp only [alloc.vec.IntoIteratorSharedVec.into_iter,whole,core.slice.Slice.iter,bind_ok] at made
    have made : ok (⟨⟨inputs,0⟩,⟨s,0⟩⟩ : core.iter.adapters.zip.Zip (core.slice.iter.Iter _) (core.slice.iter.Iter _)) = ok z := made
    cases (by simpa using made : _ = z)
    obtain ⟨rows',wrote,run⟩ := first run
    obtain ⟨rfl,rfl⟩ : rows' = new ∧ _ = out := by simpa using run
    exact stored once known each_ (assign_ok packs)
      ((zipped (Iterator.Yields.ofSlice inputs 0) (Iterator.Yields.ofSlice s 0)).map _ _ (fun e => (e.1,e.2.1)) fun _ _ => rfl) wrote

/-- **`lay_out_reordered`** does the same for a sorted list of inputs with their old offsets, and reads the inputs on several threads.
`slots` is the name of the output section in an incremental link. -/
theorem lay_out_reordered_exact {par : bald_par.Par} {files : Slice bald_input_types.ObjectFile} {deletions : bald_layout_placement.Deletions}
    {rows new : Table} {old out : bald_layout_merge_types.OutputSection} {inputs : Slice (Std.U64 × Id)} {incremental : Bool}
    (once : (inputs.val.map Prod.snd).Nodup) (known : ∀ i ∈ inputs.val.map Prod.snd, offset rows i ≠ none)
    (run : lay_out_reordered par files deletions rows old inputs incremental = ok (.Ok (),new,out)) :
    Placed (fun i => input_geometry files deletions i (if incremental then some old.name else none)) rows new old out (inputs.val.map Prod.snd) := by
  unfold lay_out_reordered at run
  have slots : core.bool.Bool.then_some incremental old.name = ok (if incremental then some old.name else none) := by cases incremental <;> rfl
  simp only [slots,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bald_par.Par.iter,
    rayon.iter.IndexedParallelIterator.with_min_len.default,rayon.iter.ParallelIterator.map.default,bind_ok] at run
  obtain ⟨it,start,run⟩ := first run
  have start : ok (⟨par,inputs⟩ : rayon.slice.Iter (Std.U64 × Id)) = ok it := start
  cases (by simpa using start : _ = it)
  obtain ⟨geometry,made,run⟩ := first run
  have each_ := ParLaws.collect_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
    (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Std.U64 × Id))) (i := ⟨⟨par,inputs⟩⟩) (ParLaws.gives_iter par inputs) _ _ made
  replace each_ : each ((fun i => input_geometry files deletions i (if incremental then some old.name else none)) ∘ Prod.snd) inputs.val = ok geometry.val := each_
  rw [each_mapped] at each_
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut] at run
  obtain ⟨⟨r,s⟩,packs,run⟩ := first run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok size =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default] at run
    obtain ⟨cf,went,run⟩ := first run
    have went : ok (core.ops.control_flow.ControlFlow.Continue size) = ok cf := went
    cases (by simpa using went : _ = cf)
    obtain ⟨z,made,run⟩ := first run
    simp only [alloc.vec.IntoIteratorSharedVec.into_iter,whole,core.slice.Slice.iter,bind_ok] at made
    have made : ok (⟨⟨inputs,0⟩,⟨s,0⟩⟩ : core.iter.adapters.zip.Zip (core.slice.iter.Iter _) (core.slice.iter.Iter _)) = ok z := made
    cases (by simpa using made : _ = z)
    obtain ⟨rows',wrote,run⟩ := first run
    obtain ⟨rfl,rfl⟩ : rows' = new ∧ _ = out := by simpa using run
    refine stored once known each_ (assign_ok packs) ?_ wrote
    have h := (zipped (Iterator.Yields.ofSlice inputs 0) (Iterator.Yields.ofSlice s 0)).map
      lay_out_reordered.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared8PairU64InputSectionIdShared9PairU64U64PairInputSectionIdU64 ()
      (fun e => (e.1.2,e.2.1)) fun _ _ => rfl
    rw [List.drop_zero,List.drop_zero] at h
    rw [List.zip_map_left,List.map_map]
    exact h

/-- **How far an input advances the section** is its size, and the alignment is that of its header. This is about links that delete no bytes
from sections, and inputs that were not compressed. -/
theorem geometry_exact {files : Slice bald_input_types.ObjectFile} {deletions : bald_layout_placement.Deletions} {i : Id}
    {f : bald_input_types.ObjectFile} {h : bald_elf_abi.Shdr} (file_ : files.val[StoredRows.file i]? = some f)
    (header : f.sections.val[StoredRows.sect i]? = some h) (plain : f.decompressed = none) (whole_ : deletions.map.entries = []) :
    ∃ align, input_geometry files deletions i none = ok (h.sh_size,align) ∧ align.val = max h.sh_addralign.val 1 := by
  obtain ⟨number,sect⟩ := i
  change Std.U32 at number sect
  have file_ : files.val[number.val]? = some f := file_
  have header : f.sections.val[sect.val]? = some h := header
  refine ⟨core.cmp.impls.OrdU64.max h.sh_addralign 1#u64,?_,?_⟩
  · obtain ⟨z,sub,wrap,value⟩ := Straight.minus64 h.sh_size 0#u64 (Nat.zero_le _)
    have same : z = h.sh_size := UScalar.eq_of_val_eq (by simpa using value)
    rw [same] at sub wrap
    unfold input_geometry bald_input_types.InputSectionId.impl.file bald_input_types.InputSectionId.impl.section
      bald_input_types.FileId.index bald_input_types.SectionId.index bald_input_types.ObjectFile.section_geometry bald_layout_placement.Deletions.total
    simp [Slice.index_usize,file_,header,plain,whole_,std.collections.hash.map.HashMap.is_empty,lift,sub,wrap,core.option.Option.map_or]
  · simp only [core.cmp.impls.OrdU64.max]
    split <;> scalar_tac

#print axioms geometry_exact
#print axioms lay_out_exact
#print axioms lay_out_reordered_exact
end LaidOut
