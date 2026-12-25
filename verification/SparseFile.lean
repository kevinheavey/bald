import CoreLinkPatch
import RelrElf

/-! A file as a list of pieces over zeros, so that `cbv` can evaluate a writer without a literal of the whole file. -/
namespace SparseFile
open Relr.Elf
/-- Byte `i`: of the first piece that has it, or zero. -/
def look : List (Nat × ByteArray) → Nat → UInt8
  | [],_ => 0
  | (p,d) :: ws,i => if h : p ≤ i ∧ i-p < d.size then d.get (i-p) h.2 else look ws i
def paint (n : Nat) (ws : List (Nat × ByteArray)) : ByteArray := ⟨Array.ofFn (n := n) fun i => look ws i⟩
theorem size_paint (n ws) : (paint n ws).size = n := by simp [paint,ByteArray.size]
theorem get_paint {n ws i} (h : i < n) : (paint n ws).data[i]? = some (look ws i) := by simp [paint,h]
theorem blank (n : Nat) : (⟨Array.replicate n 0⟩ : ByteArray) = paint n [] := by
  apply ByteArray.ext; apply Array.ext <;> simp [paint,look]
private theorem same {a b : ByteArray} (size : a.size = b.size) (all : ∀ i < a.size, a.data[i]? = b.data[i]?) : a = b := by
  apply ByteArray.ext; apply Array.ext_getElem?; intro i
  by_cases h : i < a.size
  · exact all i h
  · have x : a.data.size ≤ i := Nat.not_lt.mp h
    have y : b.data.size ≤ i := by have : b.data.size = a.size := size.symm; omega
    rw [Array.getElem?_eq_none x,Array.getElem?_eq_none y]
theorem put_paint (n ws p d) : CoreLink.Patch.put (paint n ws) p d =
    if p+d.size ≤ n then .ok (paint n ((p,d)::ws)) else .error s!"write past the end at {p}" := by
  by_cases fits : p+d.size ≤ n
  · rw [ite_eq_left fits]
    cases h : CoreLink.Patch.put (paint n ws) p d with
    | error => unfold CoreLink.Patch.put at h; rw [size_paint,ite_eq_left fits] at h; cases h
    | ok c =>
      obtain ⟨size,_,here,out⟩ := CoreLink.Patch.put_exact h
      rw [size_paint] at size
      congr 1
      refine same (by rw [size,size_paint]) fun i small => ?_
      rw [size] at small
      rw [get_paint small]
      unfold look
      split
      · rename_i inside
        have e : (c.extract p (p+d.size)).data[i-p]? = d.data[i-p]? := by rw [here]
        rw [ByteArray.data_extract,Array.getElem?_extract] at e
        have sc : c.data.size = n := size
        rw [ite_eq_left (by omega),show p+(i-p) = i from by omega] at e
        rw [e]; exact Array.getElem?_eq_getElem inside.2
      · rw [out i (by omega),get_paint small]
  · rw [ite_eq_right fits]
    unfold CoreLink.Patch.put; rw [size_paint,ite_eq_right fits]
theorem append_paint (n ws) (t : ByteArray) : paint n ws ++ t = paint (n+t.size) ((n,t)::ws) := by
  refine same (by rw [ByteArray.size_append,size_paint,size_paint]) fun i small => ?_
  rw [ByteArray.size_append,size_paint] at small
  rw [get_paint small,ByteArray.data_append,Array.getElem?_append]
  have s : (paint n ws).data.size = n := size_paint n ws
  rw [s]; unfold look
  split
  · rename_i h; rw [get_paint h,dite_eq_right (by omega)]
  · rename_i h; rw [dite_eq_left (by omega)]
    exact Array.getElem?_eq_getElem (by have : t.data.size = t.size := rfl; omega)
theorem bytes_paint (n ws p) : bytes (paint n ws) p = if p < n then (look ws p).toNat else 0 := by
  unfold bytes
  split <;> rename_i h <;> rw [size_paint] at h
  · rw [ite_eq_left h]; simp [paint,ByteArray.get]
  · rw [ite_eq_right h]
theorem extract_paint (n ws a b) : (paint n ws).extract a b = ⟨((List.range (min b n - a)).map fun i => look ws (a+i)).toArray⟩ := by
  apply ByteArray.ext; apply Array.ext_getElem?; intro i
  have s : (paint n ws).data.size = n := size_paint n ws
  rw [ByteArray.data_extract,Array.getElem?_extract,s]
  by_cases h : i < min b n - a
  · rw [ite_eq_left h,get_paint (by omega)]; simp [h]
  · rw [ite_eq_right h]; simp [Nat.not_lt.mp h]
attribute [cbv_opaque] paint
attribute [cbv_eval] size_paint put_paint append_paint bytes_paint extract_paint
end SparseFile
