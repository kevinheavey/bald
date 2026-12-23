import OutputDynSymbols
import ParLaws
import Straight

/-! Copying a table on every thread gives the same bytes as copying it at once. -/
open Aeneas Aeneas.Std Result bald_par bald_output_dyn_symbols
namespace DynSymbolsCopy

private theorem piece_copied {d s : Slice Std.U8} (h : d.len = s.len) : core.slice.Slice.copy_from_slice
    core.marker.CopyU8 d s = ok s := by
  simp [core.slice.Slice.copy_from_slice,h]

private theorem copies (n : Nat) (d s : Slice Std.U8) (h : d.val.length = s.val.length) :
    each (fun p : Slice Std.U8 × Slice Std.U8 => core.slice.Slice.copy_from_slice core.marker.CopyU8 p.1 p.2)
      ((pieces n d).zip (pieces n s)) = ok (pieces n s) := by
  have count : (pieces n d).length = (pieces n s).length := by simp [ParLaws.pieces_length,h]
  rw [ParLaws.each_pure _ Prod.snd]
  · rw [List.map_snd_zip (by omega)]
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    rw [List.getElem_zip]
    apply piece_copied
    apply UScalar.eq_of_val_eq
    have a := congrArg List.length (ParLaws.pieces_get n d i (by omega))
    have b := congrArg List.length (ParLaws.pieces_get n s i (by omega))
    simp only [List.length_take,List.length_drop] at a b
    simp only [Slice.len_val,Slice.length]
    omega

/-- Whatever the schedule, `destination` ends as `source`. -/
theorem copied (par : Par) (destination source : Slice Std.U8) (same : destination.val.length = source.val.length) :
    par_copy par destination source = ok source := by
  obtain ⟨n,size,is⟩ := Straight.sizeOne 20#i32 (by decide)
  have pos : 0 < n.val := by rw [is]; exact Nat.two_pow_pos _
  replace size : par_copy.CHUNK = ok n := by unfold par_copy.CHUNK; exact size
  have lens : Slice.len destination = Slice.len source := UScalar.eq_of_val_eq (by simpa using same)
  obtain ⟨after,put,is⟩ := ParLaws.lends_chunks_mut par destination n pos (pieces n.val source) (by
    apply List.ext_getElem
    · simp [ParLaws.pieces_length,same]
    · intro i h k
      simp only [List.getElem_map,ParLaws.pieces_get,List.length_take,List.length_drop,same])
  rw [ParLaws.pieces_flatten n.val pos] at is
  have gives := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
    (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
    (ParLaws.gives_chunks_mut par destination n) (ParLaws.gives_chunks par source n)
  have wrote := ParLaws.for_each_ok (lends := inferInstance)
    (fn := par_copy.closure.Insts.CoreOpsFunctionFnTuplePairMut3SliceU8Shared4SliceU8Tuple) () gives
    (copies n.val destination source same) (after := ⟨after,⟨par,source,n⟩⟩) (by
      change Std.bind (Lends.put _ _) _ = _
      rw [put]; simp)
  have whole : after.slice = source := Slice.ext _ _ is
  obtain ⟨_,zipped⟩ := ParLaws.zip_ok (out := inferInstance) (z := (⟨par,source,n⟩ : rayon.slice.chunks.Chunks Std.U8))
    (into := .Blanket (rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Std.U8))
    (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
    (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
    (fun _ => ⟨par,source,n⟩) (ParLaws.gives_chunks_mut par destination n) fun _ => rfl
  unfold par_copy
  simp only [lens,massert,size,ParLaws.chunks_mut_ok par destination pos,ParLaws.chunks_ok par source pos,ite_true,bind_ok]
  refine (Straight.pass zipped _).trans ?_
  refine (Straight.pass wrote _).trans ?_
  simp only [whole]

#print axioms copied
end DynSymbolsCopy
