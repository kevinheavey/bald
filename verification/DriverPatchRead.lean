import DriverCopyPair
import DriverSignedDisp

/-! Read the signed displacement from the destination of the byte stores.
The old field may contain arbitrary bytes. Later writes may touch either
side of the field, including the very next byte. -/
namespace LinkReference.Equivalence.DriverPatchRead
open SystemLink Relr.Elf LinkRoutes DriverWriters DriverCopyGaps

def signed (b : ByteArray) (p : Nat) : Int := signExtend 32 (number b p 4)

private theorem byteEq {b d : ByteArray} {i j : Nat}
    (same : b.data[i]? = d.data[j]?) : bytes b i = bytes d j := by
  have read (a : ByteArray) (k : Nat) :
      bytes a k = (a.data[k]?.getD 0).toNat := by
    by_cases h : k < a.data.size
    · rw [Array.getElem?_eq_getElem h]
      exact dite_eq_left (show k < a.size from h)
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
      exact dite_eq_right (show ¬ k < a.size from h)
  rw [read,read,same]

theorem agree {b d : ByteArray} {p q : Nat}
    (same : ∀ i < 4, b.data[p+i]? = d.data[q+i]?) : signed b p = signed d q := by
  unfold signed number Relr.Store.read
  rw [List.map_congr_left (fun i h => byteEq (same i (List.mem_range.mp h)))]

theorem slice {b d : ByteArray} {p n off : Nat}
    (full : d.size = n) (read : b.extract p (p+n) = d) (room : off+4 ≤ n) :
    signed b (p+off) = signed d off := by
  apply agree
  intro i lt
  rw [Nat.add_assoc]
  exact DriverCopyPair.slice full read (by omega)

private theorem later {ws : Stores} {j : Nat} (b : ByteArray)
    (clear : ∀ x ∈ ws, x.1 ≠ j) : (write b ws).data[j]? = b.data[j]? := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (store b x) (fun y m => clear y (List.mem_cons_of_mem _ m))).trans
      (Array.getElem?_setIfInBounds_ne (clear x List.mem_cons_self))

/-- The range and room checks suffice. In particular, no equality on
the final field, or even success of a put, is a premise. -/
theorem publish (b : ByteArray) (p : Nat) (v : Int) (ws : Stores)
    (room : p+4 ≤ b.size) (fits : -2^31 ≤ v ∧ v < 2^31)
    (away : ∀ x ∈ ws, x.1 < p ∨ p+4 ≤ x.1) :
    signed (write b (emit p (payload b p v).data.toList ++ ws)) p = v := by
  let word := payload b p v
  let patched := word.copySlice 0 b p word.size
  have len : word.size = 4 := width _ _ _
  have put : CoreLink.Patch.put b p word = .ok patched :=
    ite_eq_left (by rw [len]; exact room)
  have read := (CoreLink.Patch.put_exact put).2.2.1
  rw [len] at read
  obtain ⟨eq,_,_,decoded⟩ := DriverSignedDisp.encode fits b p
  rw [eq] at decoded
  rw [write_append,DriverWriters.put put]
  calc
    _ = signed patched p := by
      apply agree
      intro i lt
      apply later
      intro x mem
      have := away x mem
      omega
    _ = signed word 0 := by simpa using slice len read (off := 0) (by decide)
    _ = v := decoded

#print axioms slice
#print axioms publish
end LinkReference.Equivalence.DriverPatchRead

namespace LinkReference.Equivalence.DriverPatchRead
open SystemLink LinkRoutes DriverWriters DriverCopyGaps CoreLink

/-- Restore the input field in an output image, then run the actual
patch stores. Equality of the four encoded bytes is sufficient for
equality of the whole file. -/
theorem restore {out before : ByteArray} {p : Nat} {old : ByteArray} {v : Int}
    (reset : Patch.put out p old = .ok before) (len : old.size = 4)
    (encoded : out.extract p (p+4) = Machine.x86.store 4 (Patch.word 4 v)) :
    write before (emit p (payload before p v).data.toList) = out := by
  obtain ⟨size,room,_,away⟩ := Patch.put_exact reset
  rw [len] at room away
  let w := payload before p v
  have width' : w.size = 4 := width _ _ _
  have eq : out.extract p (p+4) = w :=
    encoded.trans (congrArg (Machine.x86.store 4) (DriverSignedDisp.insert before p v).symm)
  have put : Patch.put before p w = .ok (w.copySlice 0 before p w.size) :=
    ite_eq_left (by rw [width',size]; exact room)
  obtain ⟨_,_,read,other⟩ := Patch.put_exact put
  rw [width'] at read other
  rw [DriverWriters.put put]
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  by_cases outside : i < p ∨ p+4 ≤ i
  · exact (other i outside).trans (away i outside)
  have lt : i-p < 4 := by omega
  have same := (DriverCopyPair.slice width' read lt).trans
    (DriverCopyPair.slice width' eq lt).symm
  rwa [show p+(i-p) = i by omega] at same

/-- Replacing the exception with its original bytes makes the caller
an uninterrupted copy, including both neighboring instruction bytes. -/
theorem unpatched {out before raw old : ByteArray} {p q off n : Nat}
    (kept : DriverCopyPair.Retained out raw p q n [(off,4)])
    (reset : Patch.put out (p+off) old = .ok before) (len : old.size = 4)
    (src : raw.extract (q+off) (q+off+4) = old) :
    DriverCopyPair.Retained before raw p q n [] := by
  obtain ⟨_,_,read,away⟩ := Patch.put_exact reset
  rw [len] at read away
  intro i lt _
  by_cases clear : i < off ∨ off+4 ≤ i
  · rw [away _ (by omega)]
    exact kept i lt ((DriverCopyPair.outside i off).mpr clear)
  have h : i-off < 4 := by omega
  have left := DriverCopyPair.slice len read h
  have right := DriverCopyPair.slice len src h
  rw [show p+off+(i-off) = p+i by omega] at left
  rw [show q+off+(i-off) = q+i by omega] at right
  have bound : i-off < old.data.size := show i-off < old.size by omega
  exact ⟨_,left.trans (Array.getElem?_eq_getElem bound),
    right.trans (Array.getElem?_eq_getElem bound)⟩

#print axioms restore
#print axioms unpatched
end LinkReference.Equivalence.DriverPatchRead
