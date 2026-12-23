import Straight

/-! What an owned string holds after borrowed text is copied or appended to it. -/
open Aeneas Aeneas.Std Result
namespace OwnedText

abbrev bytes (t : String) : List Std.U8 := alloc.string.String.bytes t

private theorem literal_view (s : String) (h) : (toStr s h).utf8 = s.toByteArray := by
  apply ByteArray.ext
  rw [Str.utf8,toStr,Slice.from_val,ByteArray.toList_eq_data,List.map_map]
  exact Array.toList_inj.mp (by
    rw [List.toList_toArray]
    refine (List.map_congr_left (fun b _ => ?_)).trans (List.map_id _)
    exact UInt8.toNat_inj.mp ((UInt8.toNat_ofNat').trans (Nat.mod_eq_of_lt b.toBitVec.isLt)))

theorem literal_valid (s : String) (h) : (toStr s h).utf8.IsValidUTF8 := literal_view s h ▸ s.isValidUTF8

theorem owned (s : String) (h) : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr s h) = ok s := by
  obtain ⟨t,run,is⟩ := Straight.result (Str.Insts.AllocBorrowToOwnedString.to_owned.spec _ (literal_valid s h))
  rw [run,String.toByteArray_inj.mp (is.trans (literal_view s h))]

theorem unpack (b : Std.U8) : (⟨b.val.toUInt8.toBitVec⟩ : Std.U8) = b := by
  apply UScalar.eq_of_val_eq
  have h : b.val < 256 := b.bv.isLt
  change (UInt8.ofNat b.val).toNat = b.val
  simp [Nat.mod_eq_of_lt h]

theorem join (s t : String) : bytes (s ++ t) = bytes s ++ bytes t := by
  simp [bytes,alloc.string.String.bytes]

/-- A string whose bytes are given as a list. -/
theorem of_list (t : String) (l : List Std.U8) (is : t.toByteArray = ⟨(l.map fun b => b.val.toUInt8).toArray⟩) : bytes t = l := by
  rw [bytes,alloc.string.String.bytes,is]
  simp only [List.map_map]
  exact (List.map_congr_left fun b _ => unpack b).trans (List.map_id _)

theorem copy (s : Str) (valid : s.utf8.IsValidUTF8) :
    ∃ t, Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t ∧ bytes t = Slice.val s := by
  obtain ⟨t,run,is⟩ := Straight.result (Str.Insts.AllocBorrowToOwnedString.to_owned.spec _ valid)
  exact ⟨t,run,of_list t _ is⟩

theorem borrow (t : String) (few : (bytes t).length ≤ Std.Usize.max) :
    ∃ s : Str, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t = ok s ∧ Slice.val s = bytes t ∧ s.utf8.IsValidUTF8 := by
  have run : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t = ok (Slice.from (bytes t) few) := by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
    exact dite_eq_left few
  refine ⟨_,run,Slice.from_val ..,?_⟩
  have : Str.utf8 (Slice.from (bytes t) few) = t.toByteArray := by
    apply ByteArray.ext
    show (((Slice.from (bytes t) few).val.map fun b => b.val.toUInt8).toArray) = _
    rw [Slice.from_val,bytes,alloc.string.String.bytes,List.map_map]
    exact Array.toList_inj.mp (by
      rw [List.toList_toArray]
      refine (List.map_congr_left (fun b _ => ?_)).trans (List.map_id _)
      exact UInt8.toNat_inj.mp ((UInt8.toNat_ofNat').trans (Nat.mod_eq_of_lt b.toBitVec.isLt)))
  exact this ▸ t.isValidUTF8

private theorem one (b : Std.U8) (h : b.val < 128) : [b.val.toUInt8].toByteArray.IsValidUTF8 := by
  have all : ∀ i : Fin 128, [Char.ofNat i.val].utf8Encode = [UInt8.ofNat i.val].toByteArray := by decide +kernel
  have eq : [Char.ofNat b.val].utf8Encode = [b.val.toUInt8].toByteArray := all ⟨b.val,h⟩
  rw [← eq]
  exact ByteArray.isValidUTF8_utf8Encode

/-- ASCII bytes are text. -/
theorem ascii (s : Str) (small : ∀ b ∈ Slice.val s, b.val < 128) : s.utf8.IsValidUTF8 := by
  have all (l : List Std.U8) (small : ∀ b ∈ l, b.val < 128) : (l.map fun b => b.val.toUInt8).toByteArray.IsValidUTF8 := by
    induction l with
    | nil => exact ByteArray.isValidUTF8_empty
    | cons b l ih =>
      have := (one b (small _ (by simp))).append (ih fun c h => small c (by simp [h]))
      simpa [← List.toByteArray_append] using this
  have := all _ small
  have eq : ((Slice.val s).map fun b => b.val.toUInt8).toByteArray = s.utf8 := by
    apply ByteArray.ext; simp [Str.utf8]
  exact eq ▸ this

end OwnedText
