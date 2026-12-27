import DriverWritersPieces
import Aeneas

/-! Relate a slice of translated bytes to LinkRoutes stores. The split
at the base of the symbol tables preserves the preceding bytes. -/
namespace DriverDeliveredHeaders
open Aeneas Aeneas.Std LinkRoutes DriverWriters

def octets (l : List Std.U8) : List UInt8 := l.map (fun x => x.val.toUInt8)

theorem splice {b : ByteArray} {l : List Std.U8} (image : b.data.toList = octets l)
    (start : Nat) (piece : List Std.U8) (fits : start + piece.length ≤ l.length) :
    (write b (emit start (octets piece))).data.toList =
      octets (l.take start ++ piece ++ l.drop (start + piece.length)) := by
  let data : ByteArray := ⟨(octets piece).toArray⟩
  have len : data.size = piece.length := by simp [data,ByteArray.size,octets]
  have size : b.size = l.length := by
    simpa only [ByteArray.size,octets,Array.length_toList,List.length_map] using congrArg List.length image
  have ok : CoreLink.Patch.put b start data =
      .ok (b.extract 0 start ++ data ++ b.extract (start + data.size) b.size) := by
    rw [CoreLink.Patch.put,ite_eq_left (by omega),ByteArray.copySlice_eq_append]
    have k : min data.size (data.data.size - 0) = data.size := by change min data.size (data.size - 0) = _; omega
    rw [k,Nat.zero_add,ByteArray.extract_zero_size]
    rfl
  have done := put ok
  rw [show data.data.toList = octets piece by simp [data]] at done
  rw [done,len,size]
  simp [ByteArray.data_extract,List.extract,image,octets,data,List.map_take,List.map_drop]

theorem before {b : ByteArray} {ws : Stores} {base : Nat}
    (later : ∀ x ∈ ws, base ≤ x.1) :
    (write b ws).data.toList.take base = b.data.toList.take base := by
  apply List.ext_getElem?
  intro i
  by_cases early : i < base
  · rw [List.getElem?_take_of_lt early,List.getElem?_take_of_lt early]
    simp only [Array.getElem?_toList]
    induction ws generalizing b with
    | nil => rfl
    | cons x xs ih =>
      have ne : x.1 ≠ i := Nat.ne_of_gt (early.trans_le (later x List.mem_cons_self))
      change (write (store b x) xs).data[i]? = _
      rw [ih (fun y m => later y (List.mem_cons_of_mem _ m))]
      simp [store,ne]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
        List.getElem?_eq_none (by simp only [List.length_take]; omega)]

#print axioms splice
#print axioms before
end DriverDeliveredHeaders
