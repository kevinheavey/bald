import ValidatedField
import LinkHistoryStores

/-! The small-field store in bald-output-patch. Translate both slice
operations and the write-back of the mutable borrow. The unused tail
of the Rust eight-byte array is unconstrained. -/
open Aeneas Aeneas.Std Result ValidatedField ValidatedField.bald_output_patch_validate
namespace LinkPatch.Field
set_option maxHeartbeats 800000

abbrev Buffer := Slice Std.U8

def width (w : ValidatedWrite) := w.output.end.val - w.output.start.val

def Valid (w : ValidatedWrite) (n : Nat) :=
  w.output.start.val ≤ w.output.end.val ∧ w.output.end.val ≤ n ∧ width w ≤ 8

def payload (w : ValidatedWrite) := w.bytes.val.take (width w)

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

variable {w : ValidatedWrite} {s : Buffer}

theorem length (v : Valid w s.val.length) : (payload w).length = width w := by
  simp [payload,Nat.min_eq_left v.2.2]

theorem source (v : Valid w s.val.length) :
    ∃ b, ValidatedWrite.impl.bytes w = ok b ∧ b.val = payload w := by
  have h := v.1
  unfold ValidatedWrite.impl.bytes ValidatedRange.impl.len
  obtain ⟨n,sub,eq,_⟩ := returned (Usize.sub_spec (x := w.output.end) (y := w.output.start) h)
  rw [sub,bind_ok]
  have bound : n.val ≤ 8 := by rw [eq]; exact v.2.2
  obtain ⟨b,cut,body,_⟩ := returned
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ w.bytes.to_slice (by simpa))
  exact ⟨b,cut,by simp [body,List.slice,eq,payload,width]⟩

theorem store (v : Valid w s.val.length) :
    ∃ t, apply_validated_write s w = ok t ∧
      t.val = s.val.setSlice! w.output.start.val (payload w) := by
  obtain ⟨b,input,body⟩ := source v
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := returned
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ⟨w.output.start,w.output.end⟩ s v.1 v.2.1)
  have size : a.length = b.length := by
    change a.val.length = b.val.length
    rw [body,length v]
    exact len
  obtain ⟨c,copy,rfl⟩ := returned (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a b size)
  refine ⟨back c,?_,?_⟩
  · simp only [apply_validated_write,ValidatedWrite.impl.output,ValidatedRange.impl.as_range,
      bind_ok,Slice.index_mut_SliceIndexRangeUsizeSliceInst,cut,input,uncurry,copy]
  · rw [put,Slice.setSlice!_val,body]

end LinkPatch.Field
