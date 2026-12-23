import PeIncrSelection
import ParLaws
import Straight

/-! Images are compared in pieces, on every thread. -/
open Aeneas Aeneas.Std Result bald_par bald_pe_incr_selection
namespace ImageSame

/-- Whatever the schedule, `same` tells whether the bytes are equal. -/
theorem same_exact (par : Par) (a b : Slice Std.U8) : same par a b = ok (decide (a.val = b.val)) := by
  unfold same
  by_cases lens : Slice.len a = Slice.len b
  case neg =>
    have : a.val ≠ b.val := fun h => lens (UScalar.eq_of_val_eq (by simp [h]))
    simp [lens,this]
  have count : a.val.length = b.val.length := by simpa using congrArg UScalar.val lens
  obtain ⟨n,size,is⟩ := Straight.sizeOne 20#i32 (by decide)
  have pos : 0 < n.val := by rw [is]; exact Nat.two_pow_pos _
  replace size : same.PIECE = ok n := by unfold same.PIECE; exact size
  obtain ⟨_,zipped⟩ := ParLaws.zip_ok (out := inferInstance) (z := (⟨par,b,n⟩ : rayon.slice.chunks.Chunks Std.U8))
    (into := .Blanket (rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Std.U8))
    (left := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
    (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
    (fun _ => ⟨par,b,n⟩) (ParLaws.gives_chunks par a n) fun _ => rfl
  have every := ParLaws.all_ok (g := fun p : Slice Std.U8 × Slice Std.U8 => p.1.val.map UScalar.val == p.2.val.map UScalar.val)
    (fn := same.closure.Insts.CoreOpsFunctionFnTuplePairShared3SliceU8Shared4SliceU8Bool) ()
    (ParLaws.gives_zip (left := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
      (ParLaws.gives_chunks par a n) (ParLaws.gives_chunks par b n))
    fun p _ => core.slice.cmp.PartialEqSlice.eq_u8 p.1 p.2
  simp only [lens,size,ParLaws.chunks_ok par a pos,ParLaws.chunks_ok par b pos,ite_true,bind_ok]
  refine (Straight.pass zipped _).trans (every.trans (congrArg ok ?_))
  rw [Bool.eq_iff_iff,List.all_eq_true,decide_eq_true_iff]
  have same : (pieces n.val a).length = (pieces n.val b).length := by simp [ParLaws.pieces_length,count]
  constructor
  · intro h
    rw [← ParLaws.pieces_flatten n.val pos a,← ParLaws.pieces_flatten n.val pos b]
    congr 1
    apply List.ext_getElem (by simpa using same)
    intro i hi hj
    simp only [List.length_map] at hi hj
    have := h ((pieces n.val a)[i],(pieces n.val b)[i]) (List.mem_iff_getElem.mpr ⟨i,by simp [hi,hj],List.getElem_zip⟩)
    simp only [beq_iff_eq] at this
    simpa using List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) this
  · intro h p hp
    cases Slice.ext _ _ h
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    simp [List.getElem_zip]

#print axioms same_exact
end ImageSame
