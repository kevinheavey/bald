import DriverHeaderNoteRun

/-! The actual write_notes loop. No range, size or initialization
condition is needed on the image when the iterator starts empty. -/
namespace DriverNoteCopy
open Aeneas Aeneas.Std Result bald_output_notes DriverHeaderNote

abbrev Image := bald_parallel_write.image.ImageMut

theorem stop (out : Image) (iter : alloc.vec.into_iter.IntoIter NoteBytes.Piece)
    (nil : iter.val = []) :
    write_notes_loop iter out = ok (out.bytes.ptr,out.bytes.len) := by
  unfold write_notes_loop
  rw [loop.eq_def]
  have step : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> simp_all
  simp only [write_notes_loop.body,step,bind_ok,uncurry_apply_pair]

variable (σ : Type) [Foreign σ]

theorem unchanged (out : Image) (own : Slice NoteBytes.Own) {l : NoteLayout}
    (ordinary : Ordinary l) (off : l.build_id = none) :
    write_notes (σ := σ) out l own = ok out := by
  rw [write_notes,empty σ ordinary off]
  have halt (x : Image) :
      write_notes_loop (alloc.vec.Vec.new NoteBytes.Piece) x = ok (x.bytes.ptr,x.bytes.len) :=
    stop _ _ rfl
  simp only [bind_ok,alloc.vec.IntoIteratorVec.into_iter,alloc.vec.into_iter.IntoIter,halt]
  rfl

#print axioms unchanged
end DriverNoteCopy
