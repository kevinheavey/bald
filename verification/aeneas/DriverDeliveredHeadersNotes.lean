import DriverDeliveredHeadersStores
import HeaderStage

/-! Replay the note pieces returned by the translated notes call, in
order. A later piece may overwrite part of an earlier one. -/
namespace DriverDeliveredHeaders
open Aeneas Aeneas.Std LinkRoutes DriverWriters HeaderStage

def noteStores (ps : List NoteBytes.Piece) : Stores :=
  ps.flatMap fun q => emit q.1.val (octets q.2.val)

private theorem longer (l : List Std.U8) (q : NoteBytes.Piece) :
    l.length ≤ (lay l q).length := by
  simp only [lay,List.length_append,List.length_take,List.length_drop]
  omega

private theorem grows (l : List Std.U8) (ps : List NoteBytes.Piece) :
    l.length ≤ (ps.foldl lay l).length := by
  induction ps generalizing l with
  | nil => exact Nat.le_refl _
  | cons q ps ih => exact (longer l q).trans (ih _)

theorem notes {b : ByteArray} {l : List Std.U8} {ps : List NoteBytes.Piece}
    (bytes : b.data.toList = octets l) (size : (ps.foldl lay l).length = l.length) :
    (write b (noteStores ps)).data.toList = octets (ps.foldl lay l) := by
  induction ps generalizing l b with
  | nil => exact bytes
  | cons q ps ih =>
    rw [List.foldl_cons] at size ⊢
    have same := Nat.le_antisymm ((grows (lay l q) ps).trans_eq size) (longer l q)
    rw [noteStores,List.flatMap_cons,write_append]
    apply ih _ (size.trans same.symm)
    by_cases empty : q.2.val = []
    · simpa [lay,empty,octets,emit,write] using bytes
    apply splice bytes
    have pos : 0 < q.2.val.length := List.length_pos_of_ne_nil empty
    simp only [lay,List.length_append,List.length_take,List.length_drop] at same
    omega

#print axioms notes
end DriverDeliveredHeaders
