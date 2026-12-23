import MachoOctets

/-! A word that Bald stores in the image, as a write of the reference. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le file put)
open MachoOctets
namespace MachoStore

/-- The image as the reference reads it. -/
def whole (s : Slice Std.U8) : ByteArray := file (octets s.val)

@[simp] theorem whole_size (s : Slice Std.U8) : (whole s).size = s.val.length := by simp [whole]

private theorem set_file (l : List UInt8) (p : Nat) (c : UInt8) : (file l).set! p c = file (l.set p c) := by
  simp [file,ByteArray.set!]

theorem put_file : ∀ (s l : List UInt8) (p : Nat), p + s.length ≤ l.length →
    put (file l) p s = file (l.take p ++ s ++ l.drop (p + s.length))
  | [], l, p, _ => by simp [put]
  | c :: s, l, p, fit => by
    simp only [List.length_cons] at fit
    rw [put,set_file,put_file s _ _ (by simp; omega)]
    congr 1
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    have t : (l.set p c).take p = l.take p := by rw [List.take_set,List.set_eq_of_length_le (by simp)]
    have d : (l.set p c).drop (p + 1 + s.length) = l.drop (p + (s.length + 1)) := by
      rw [List.drop_set_of_lt (by omega)]; congr 1; omega
    simp only [t,d,List.getElem_set_self,List.append_assoc,List.cons_append,List.nil_append,List.length_cons]

/-- `image[at..at + 8].copy_from_slice(&word.to_le_bytes())` -/
theorem store (image : Slice Std.U8) (at_ : Std.Usize) (w : Std.U64) (room : at_.val + 8 ≤ image.val.length) :
    ∃ n a back, at_ + 8#usize = ok n ∧ Std.Usize.wrapping_add at_ 8#usize = n ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) image
        {start := at_, «end» := n} = ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice (core.num.U64.to_le_bytes w)) =
        ok (Array.to_slice (core.num.U64.to_le_bytes w)) ∧
      whole (back (Array.to_slice (core.num.U64.to_le_bytes w))) = put (whole image) at_.val (le 8 w.val) := by
  have top : image.val.length ≤ Std.Usize.max := image.property
  have is : (Array.to_slice (core.num.U64.to_le_bytes w)).val = w.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U64.to_le_bytes]
  have len : (Array.to_slice (core.num.U64.to_le_bytes w)).val.length = 8 := by rw [is]; simp
  have eight : octets (Array.to_slice (core.num.U64.to_le_bytes w)).val = le 8 w.val := by
    rw [octets,is,List.map_map]; exact little 8 w.bv rfl
  generalize Array.to_slice (core.num.U64.to_le_bytes w) = b at *
  obtain ⟨n,add,wadd,is⟩ := Straight.plusSize at_ 8#usize (by change at_.val + 8 ≤ _; omega)
  have is' : n.val = at_.val + 8 := is
  obtain ⟨⟨a,back⟩,cut,_,size,put_⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨at_,n⟩ image
      (by change at_.val ≤ n.val; omega) (by change n.val ≤ image.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a b (by
    change a.val.length = b.val.length
    have : a.val.length = n.val - at_.val := size
    omega))
  subst same
  refine ⟨n,a,back,add,wadd,cut,copy,?_⟩
  have fits : min 8 (image.val.length - at_.val) = 8 := by omega
  rw [whole,put_,Slice.setSlice!_val,whole,← eight,put_file _ _ _ (by simp; omega)]
  simp only [List.setSlice!,octets,List.map_append,List.map_take,List.map_drop,List.length_map,len,fits]
  rw [List.take_of_length_le (l := List.map octet c.val) (by simp; omega)]

end MachoStore
