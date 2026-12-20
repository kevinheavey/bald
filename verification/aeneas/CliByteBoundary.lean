import Aeneas
import CliDriver

/-! Splitting a UTF-8 string immediately after an ASCII byte is safe.
This includes a non-ASCII suffix and an empty suffix. -/
open Aeneas Aeneas.Std
namespace CliNumeric

private theorem bytes (bs : ByteArray) : bs.toList = bs.data.toList := by
  have aux : ∀ i (r : List UInt8), ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r hi ih =>
      have h : i < bs.data.toList.length := by simpa using hi
      have get : bs.get! i = bs.data.toList[i] := by
        rw [Array.getElem_toList]
        cases bs with | mk data =>
          exact getElem!_pos data i hi
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append, get]
      exact congrArg (r.reverse ++ ·) (List.drop_eq_getElem_cons h).symm
    | case2 i r hi =>
      rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi), List.append_nil]
  simpa [ByteArray.toList] using aux 0 []

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem valid_one (b : UInt8) (h : b.toNat < 128) : [b].toByteArray.IsValidUTF8 := by
  have one : ∀ i : Fin 128, [Char.ofNat i.val].utf8Encode = [UInt8.ofNat i.val].toByteArray := by
    decide +kernel
  have eq : [Char.ofNat b.toNat].utf8Encode = [b].toByteArray := by
    simpa using one ⟨b.toNat, h⟩
  rw [← eq]
  exact ByteArray.isValidUTF8_utf8Encode

private theorem start_byte (b : UInt8) (first : b.IsUTF8FirstByte) :
    b.toNat < 128 ∨ 192 ≤ b.toNat := by
  have test : ∀ i : Fin 256, (UInt8.ofNat i.val).IsUTF8FirstByte → i.val < 128 ∨ 192 ≤ i.val := by
    decide +kernel
  exact test ⟨b.toNat, b.toNat_lt⟩ (by simpa using first)

private theorem after (s : String) (i : Nat) (hi : i < s.toByteArray.size)
    (ascii : s.toByteArray[i].toNat < 128) : (String.Pos.Raw.mk (i+1)).IsValid s := by
  have eq : s.toByteArray.extract i (i+1) = [s.toByteArray[i]].toByteArray := by
    apply ByteArray.ext_getElem
    · simp; simp at hi; omega
    · intro j hj hj'
      have z : j = 0 := by simp at hj'; omega
      subst j
      rw [ByteArray.getElem_extract]
      simp
  have valid := valid_one _ ascii
  rw [← eq] at valid
  have le : String.Pos.Raw.mk (i+1) ≤ s.rawEndPos := by simpa [String.Pos.Raw.le_iff] using hi
  have positions := (String.Pos.Raw.isValidUTF8_extract_iff ⟨i⟩ _ (by simp [String.Pos.Raw.le_iff]) le).mp valid
  exact (positions.resolve_left (by simp)).2

def AsciiEdges (s : Str) :=
  ∀ i (b : Std.U8), (Slice.val s)[i]? = some b → b.val < 128 → Str.boundary s (i+1)

theorem ascii_edges (s : String) (h : s.toByteArray.size ≤ Std.U32.max) : AsciiEdges (toStr s h) := by
  intro i b at_i ascii
  simp only [toStr, Slice.from_val, bytes, List.getElem?_map] at at_i
  obtain ⟨u, hit, rfl⟩ := Option.map_eq_some_iff.mp at_i
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have lt : i < s.toByteArray.size := by simpa using hi
  have small : s.toByteArray[i].toNat < 128 := by
    rw [ByteArray.getElem_eq_getElem_data]
    simp only [Array.getElem_toList] at ascii
    exact ascii
  rcases String.Pos.Raw.isValid_iff_isUTF8FirstByte.mp (after s i lt small) with endp | ⟨inside, first⟩
  · have size : i+1 = s.toByteArray.size := by simpa [String.Pos.Raw.ext_iff] using endp
    simp [Str.boundary, toStr, bytes, size]
  · have next : i+1 < s.toByteArray.data.toList.length := by simpa [String.Pos.Raw.lt_iff] using inside
    have head := start_byte _ first
    simp only [String.getUTF8Byte, ByteArray.getElem_eq_getElem_data] at head
    simp [Str.boundary, toStr, bytes, List.getElem?_eq_getElem next]
    exact Or.inr head

theorem values (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    (Slice.val (toStr s h)).map UScalar.val = CliDriver.bytes s := by
  simp only [CliDriver.bytes, toStr, Slice.from_val, List.map_map]
  rfl

theorem identical {x y : String} {hx : x.toByteArray.size ≤ Std.U32.max} {hy : y.toByteArray.size ≤ Std.U32.max} :
    toStr x hx = toStr y hy ↔ x = y := by
  constructor
  · intro same
    have encoded := congrArg (fun s : Str => (Slice.val s).map UScalar.val) same
    simp only [values, CliDriver.bytes, bytes, List.map_inj_right (fun _ _ => UInt8.toNat.inj)] at encoded
    apply String.toByteArray_inj.mp
    have data : x.toByteArray.data = y.toByteArray.data := by simpa using congrArg List.toArray encoded
    exact congrArg ByteArray.mk data
  · rintro rfl
    rfl

end CliNumeric
