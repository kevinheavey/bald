import DriverIndexedBodiesLoop
import DriverIndexedBodiesCollect

/-! The production sequential branch from loaded files to MaterializedInputs.
The LLBC projection fails at entry to Work::Lazy in resolve. No successful
execution below can have used that arm or the parallel collector. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator alloc.vec
open indexed_rust indexed_rust.bald_input_types
open DriverProductionMaterialize
namespace DriverIndexedBodies

variable {σ : Type} [Foreign σ]

theorem construct (v : Vec (Std.Usize × ObjectFile (σ := σ)))
    (dsos : Vec (bald_dynamic.SharedObject (σ := σ))) (indices : Vec Std.Usize) :
    MaterializedInputs.new v dsos indices =
      ok { files := .from (v.val.map Prod.snd) (by simp), dsos,
           file_indices := .from (v.val.map Prod.fst) (by simp), dso_indices := indices } := by
  have h := DriverIndexedBodiesStd.unzip_vec v
  simp [MaterializedInputs.new,IntoIteratorVec.into_iter,into_iter.IntoIter,
    indexed_rust.core.iter.traits.iterator.Iterator.unzip.default,
    indexed_rust.alloc.vec.Vec.Insts.CoreDefaultDefault]
  erw [h]
  simp

#print axioms construct

variable (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))
  (pre : Option (PreParsed (σ := σ)))

private abbrev resolve :=
  materialize_pre_indexed.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeWorkResultPairUsizeShared4ObjectFileError
    (σ := σ)

theorem sequential (v : Vec (Std.Usize × ObjectFile (σ := σ))) :
    Iterator.collect.default
      (IteratorMap (IteratorVecIntoIter _) resolve)
      (indexed_rust.core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult
        anyhow.Error (core.iter.traits.collect.FromIteratorVec _))
      ⟨eagerWork v, ((pre,storage),par)⟩ = ok (.Ok v) := by
  apply DriverIndexedBodiesStd.collect_vec resolve ((pre,storage),par)
    (fun x => (x.1, materialize_pre_indexed.Work.Eager x.2)) v
  rintro ⟨i,obj⟩
  simp [
    materialize_pre_indexed.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeWorkResultPairUsizeShared4ObjectFileError.call_mut,
    materialize_pre_indexed.closure.Insts.CoreOpsFunctionFnPairShared10ParPairUsizeWorkResultPairUsizeShared4ObjectFileError.call]
  rfl

#print axioms sequential

/-- The indices of kept inputs refer to the original enumeration, not
to the compacted list. No assumption on lengths or on PreParsed. -/
theorem indexed (loaded : Vec (LoadedFile (σ := σ))) (live : Slice Bool)
    (files : List (ObjectFile (σ := σ))) (shape : loaded.val = files.map LoadedFile.Eager) :
    ∃ v : Vec (Std.Usize × ObjectFile (σ := σ)), v.val.map number = kept files live.val ∧
      materialize_pre_indexed par storage loaded live pre =
        ok (.Ok { files := .from (v.val.map Prod.snd) (by simp), dsos := .new _,
                  file_indices := .from (v.val.map Prod.fst) (by simp), dso_indices := .new _ }) := by
  obtain ⟨v,run,order⟩ := eager_loop loaded live files shape
  obtain ⟨rest,scan⟩ := no_lazy v
  refine ⟨v,order,?_⟩
  have seq := sequential par storage pre v
  unfold resolve at seq
  simp at run
  simp [materialize_pre_indexed,IntoIteratorVec.into_iter,into_iter.IntoIter,
    Iterator.zip.trait_default,Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    Iterator.enumerate.trait_default,Iterator.enumerate.default,
    core.slice.Slice.iter,Iterator.map.default,
    core.result.Result.Insts.CoreOpsTry.branch,construct]
  erw [run]
  simp [scan]
  erw [seq]
  simp

#print axioms indexed

/-- At the direct caller, files is the list of Parsed.file projections in
occurrence order. Each shared ObjectFile survives intact, including origin.
The two DSO vectors are empty and there are no gaps in the indices. -/
theorem all_eager (loaded : Vec (LoadedFile (σ := σ))) (live : Slice Bool)
    (files : List (SharedTypes.bald_input_types.ObjectFile (σ := σ)))
    (shape : loaded.val = files.map LoadedFile.Eager)
    (all : live.val = List.replicate files.length true) :
    ∃ out, materialize_pre_indexed par storage loaded live pre = ok (.Ok out) ∧
      out.files.val = files ∧ out.file_indices.val.map (·.val) = List.range files.length ∧
      out.dsos.val = [] ∧ out.dso_indices.val = [] := by
  obtain ⟨v,order,run⟩ := indexed par storage pre loaded live files shape
  rw [all,all_live] at order
  refine ⟨_,run,?_,?_,by simp,by simp⟩
  · have h := congrArg (List.map Prod.snd) order
    simpa [List.map_map,Function.comp_def,number,List.zipIdx_map_fst] using h
  · have h := congrArg (List.map Prod.fst) order
    simpa [List.map_map,Function.comp_def,number,List.zipIdx_map_snd,List.range_eq_range'] using h

#print axioms all_eager

end DriverIndexedBodies
