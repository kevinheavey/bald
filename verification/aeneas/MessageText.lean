import Straight

/-! Error messages are valid text, so making one never fails. -/
open Aeneas Aeneas.Std Result
namespace MessageText

theorem owned (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr s h) = ok s := by
  have same : (toStr s h).utf8 = s.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [Str.utf8,toStr,Slice.from_val,List.map_map]
    refine Eq.trans (List.map_congr_left (g := id) ?_) ?_
    · intro x _
      change UInt8.ofNat x.toNat = x
      simp
    · simp [ByteArray.toList_eq_data]
  have valid : (toStr s h).utf8.IsValidUTF8 := same ▸ s.isValidUTF8
  obtain ⟨t,run,is⟩ := Straight.result (Str.Insts.AllocBorrowToOwnedString.to_owned.spec _ valid)
  rw [same] at is
  exact run.trans (congrArg ok (String.toByteArray_inj.mp is))

end MessageText
