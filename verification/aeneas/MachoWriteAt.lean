import MachoOctets

/-! Writing bytes into an image at a cursor, as `bald_macho_core::put` does. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoOctets (octets)
namespace MachoWriteAt

/-- The image `out` holds `done_` up to the cursor and `rest` behind it. -/
def At (out : Slice Std.U8) (off : Std.Usize) (done_ rest : List UInt8) : Prop := octets out.val = done_ ++ rest ∧ off.val = done_.length

/-- What a copy at the cursor leaves. -/
theorem copy {out : Slice Std.U8} {off : Std.Usize} {pre rest : List UInt8} (at_ : At out off pre rest) (b : Slice Std.U8)
    (room : b.val.length ≤ rest.length) :
    ∃ e, off + Slice.len b = ok e ∧ Std.Usize.wrapping_add off (Slice.len b) = e ∧
    ∃ s back z, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s b = ok z ∧ At (back z) e (pre ++ octets b.val) (rest.drop b.val.length) := by
  obtain ⟨is,off_⟩ := at_
  have long : out.val.length = pre.length + rest.length := by simpa using congrArg List.length is
  have top : out.val.length ≤ Std.Usize.max := out.property
  have size : (Slice.len b).val = b.val.length := by simp
  obtain ⟨e,add,wadd,e_⟩ := Straight.plusSize off (Slice.len b) (by omega)
  rw [size] at e_
  refine ⟨e,add,wadd,?_⟩
  obtain ⟨⟨s,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨off,e⟩ out
      (by change off.val ≤ e.val; omega) (by change e.val ≤ out.val.length; omega))
  obtain ⟨z,copied,eq⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b (by
    change s.val.length = b.val.length
    have : s.val.length = e.val - off.val := len
    omega))
  subst eq
  refine ⟨s,back,_,cut,copied,?_,by simp; omega⟩
  rw [put,Slice.setSlice!_val]
  change octets (List.setSlice! out.val off.val z.val) = _
  have fits : min z.val.length (out.val.length-off.val) = z.val.length := by omega
  simp only [List.setSlice!,fits,List.take_length,octets,List.map_append,List.map_take,List.map_drop]
  rw [show out.val.map MachoOctets.octet = pre ++ rest from is,off_,List.take_left' rfl,List.drop_append]
  simp

theorem word32 (x : Std.U32) : octets (Array.to_slice (core.num.U32.to_le_bytes x)).val = le 4 x.val := by
  have is : (Array.to_slice (core.num.U32.to_le_bytes x)).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U32.to_le_bytes]
  rw [is,octets,List.map_map]; exact MachoOctets.little 4 x.bv rfl

theorem word64 (x : Std.U64) : octets (Array.to_slice (core.num.U64.to_le_bytes x)).val = le 8 x.val := by
  have is : (Array.to_slice (core.num.U64.to_le_bytes x)).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U64.to_le_bytes]
  rw [is,octets,List.map_map]; exact MachoOctets.little 8 x.bv rfl

theorem size32 (x : Std.U32) : (Array.to_slice (core.num.U32.to_le_bytes x)).val.length = 4 := by
  simp

theorem size64 (x : Std.U64) : (Array.to_slice (core.num.U64.to_le_bytes x)).val.length = 8 := by
  simp

/-- The fields of a record, which the reference's `record` gives if every number fits. -/
def fields (l : List (Nat × Nat)) : List UInt8 := l.flatMap fun (n,v) => le n v

theorem fields_record : ∀ {l : List (Nat × Nat)}, (∀ x ∈ l, x.2 < 256^x.1) → MachoLink.Tables.record l = .ok (fields l)
  | [], _ => rfl
  | (n,v) :: r, h => by
    simp only [MachoLink.Tables.record,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq]
    exact ⟨(),h _ (List.mem_cons_self ..),_,fields_record fun x hx => h x (List.mem_cons_of_mem _ hx),rfl⟩

end MachoWriteAt
