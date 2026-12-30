import PeField
import LinkFields
import CoreLinkFill

/-! A relocated field of the Rust's buffer, as the claim about the finished file sees it. -/
open Aeneas Aeneas.Std Result
open LinkBytes (bytes)
namespace PeFieldPut

/-- The number in a field is the one that the claim reads. -/
theorem number_word (l : List Std.U8) (p n : Nat) (fits : p+n ≤ l.length) : Relr.Elf.number (bytes l) p n = PeField.word l p n := by
  have h := LinkFields.field_unsigned l p n fits
  simp only [CoreLink.field,LinkBytes.bytes_size,fits,ite_true,Except.ok.injEq] at h
  exact h

/-- Storing a field changes the section as `Put` says. -/
theorem put_stored {a b : Slice Std.U8} {p n v : Nat} (room : p+n ≤ a.val.length) (h : PeField.Stored a b p n v) :
    CoreLink.Patch.Put (bytes a.val) (bytes b.val) p n v where
  room := by rw [LinkBytes.bytes_size]; exact room
  size := by rw [LinkBytes.bytes_size,LinkBytes.bytes_size]; exact h.length
  value := by rw [number_word _ _ _ (by rw [h.length]; exact room)]; exact h.value
  others := by
    intro i out
    have := h.others i out
    simp only [bytes,List.data_toByteArray,List.getElem?_toArray,List.getElem?_map,this]

#print axioms put_stored
end PeFieldPut
