import LeFields
import LinkBytes
import CoreLinkPatch

/-! Little-endian fields in Rust's slices as the reference linkers read,
encode and store them. The lemmas hold for fields of any width. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace LinkFields

private theorem bytes_array (l : List Std.U8) : (bytes l).data = (l.map raw).toArray := by simp [bytes]

private theorem bytes_data (l : List Std.U8) (i : Nat) : (bytes l).data[i]? = l[i]?.map raw := by simp [bytes_array]

/-- A part of a slice is the same part of the file. -/
theorem bytes_extract (l : List Std.U8) (p n : Nat) : (bytes l).extract p (p+n) = bytes (Stub.field l p n) := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  simp only [ByteArray.data_extract,Array.getElem?_extract,bytes_data,Stub.field,List.getElem?_take,List.getElem?_drop]
  have : (bytes l).data.size = l.length := bytes_size l
  by_cases h : i < n
  · by_cases k : p+i < l.length
    · rw [ite_eq_left (by omega),ite_eq_left h]
    · rw [ite_eq_right (by omega),ite_eq_left h,List.getElem?_eq_none (by omega)]; rfl
  · rw [ite_eq_right (by omega),ite_eq_right h]; rfl

private theorem number_unsigned (l : List Std.U8) (p n : Nat) (fits : p+n ≤ l.length) :
    Relr.Elf.number (bytes l) p n = Stub.unsigned (Stub.field l p n) := by
  have byteAt (k : Nat) (h : k < l.length) : Relr.Elf.bytes (bytes l) k = l[k].val := by
    have h' : k < (bytes l).size := by simpa using h
    simp only [Relr.Elf.bytes,h',↓reduceDIte]
    change ((bytes l).data[k]).toNat = _
    simp [bytes_array,raw]
  induction n generalizing p with
  | zero => simp [Relr.Elf.number,Relr.Store.read,Relr.value,Stub.field,Stub.unsigned]
  | succ n ih =>
    have step : Relr.Elf.number (bytes l) p (n+1) = Relr.Elf.bytes (bytes l) p + 256*Relr.Elf.number (bytes l) (p+1) n := by
      simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,List.map_map,Relr.value,Nat.add_zero]
      congr 4
      funext i; simp only [Function.comp_apply]; congr 1; omega
    have cut : Stub.field l p (n+1) = l[p] :: Stub.field l (p+1) n := by
      simp only [Stub.field]
      rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons]
    rw [step,byteAt p (by omega),ih (p+1) (by omega),cut,Stub.unsigned]

/-- Reading: the reference finds the number that Rust's `from_le_bytes`
gives, by `Stub.word32` and its neighbours. -/
theorem field_unsigned (l : List Std.U8) (p n : Nat) (fits : p+n ≤ l.length) :
    CoreLink.field (bytes l) p n = .ok (Stub.unsigned (Stub.field l p n)) := by
  simp only [CoreLink.field,bytes_size,fits,ite_true,number_unsigned]

/-- Writing: little-endian bytes are the reference's encoding of their value. -/
theorem fixed (l : List Std.U8) : bytes l = CoreLink.putFixed l.length (Stub.unsigned l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have small : b.val < 256 := b.hBounds
    rw [bytes_cons,List.length_cons,CoreLink.putFixed,Stub.unsigned]
    rw [show (b.val + 256*Stub.unsigned l)/256 = Stub.unsigned l by omega,← ih]
    congr 2
    exact raw_ofNat _ _ (by simp)

/-- Storing a field is the reference's `Patch.put`. -/
theorem patched (out data : List Std.U8) (p : Nat) (fits : p+data.length ≤ out.length) :
    CoreLink.Patch.put (bytes out) p (bytes data) = .ok (bytes (out.setSlice! p data)) := by
  simp only [CoreLink.Patch.put,bytes_size,fits,ite_true,Except.ok.injEq]
  have all : min data.length (out.length-p) = data.length := by omega
  rw [ByteArray.copySlice_eq_append]
  simp only [List.setSlice!,all,List.take_length]
  apply ByteArray.ext
  have rest : ((out.map raw).drop (p+data.length)).take (out.length-(p+data.length)) =
      (out.map raw).drop (p+data.length) := List.take_of_length_le (by simp)
  simp [bytes_array,rest,List.take_of_length_le]

/-- The two's complement value agrees with the reference's. -/
theorem signed (l : List Std.U8) : CoreLink.signed 4 (Stub.unsigned l) = Stub.signed l := by
  simp [CoreLink.signed,Stub.signed]

end LinkFields
