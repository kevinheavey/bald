import DriverCopyGaps
import DriverNoChangeBytes

/-! Compare the opened executable directly with the input object. Offsets
in the exception list are relative to the contribution, never to either
file. Missing bytes cannot satisfy the comparison, even at a zero. -/
namespace DriverCopyPair
open SystemLink SystemLink.Meaning SectionMeans DriverCopyGaps

def Retained (out raw : ByteArray) (p q n : Nat) (fields : List Case.Change) : Prop :=
  ∀ j < n, ¬ Covered fields j →
    ∃ v, out.data[p+j]? = some v ∧ raw.data[q+j]? = some v

variable {out raw : ByteArray} {p q n off : Nat} {fields : List Case.Change}

theorem outside (j off : Nat) :
    ¬ Covered [(off,4)] j ↔ j < off ∨ off+4 ≤ j := by
  simp only [Covered,List.mem_singleton,exists_eq_left]
  omega

theorem slice {d : ByteArray} (full : d.size = n)
    (read : raw.extract q (q+n) = d) {j : Nat} (lt : j < n) :
    raw.data[q+j]? = d.data[j]? := by
  have len := congrArg ByteArray.size read
  rw [ByteArray.size_extract,full] at len
  have room : j < min (q+n) raw.data.size - q := by
    change j < min (q+n) raw.size - q
    omega
  have h := congrArg (fun b : ByteArray => b.data[j]?) read
  simpa only [ByteArray.data_extract,Array.getElem?_extract,ite_eq_left room] using h

/-- The writer replay supplies the output side. The input slice must
belong to the same decoded contribution, before any relocation. -/
theorem patched {c : Case} {d : Contribution}
    (run : Replay c d p off) (input : raw.extract q (q+d.size) = d.data) :
    Retained c.bytes raw p q d.size [(off,4)] := by
  intro j lt clear
  rw [gap run j lt ((outside j off).mp clear),slice run.full input lt]
  have inside : j < d.data.data.size := show j < d.data.size by rw [run.full]; exact lt
  exact ⟨_,Array.getElem?_eq_getElem inside,Array.getElem?_eq_getElem inside⟩

/-- Replay the adjacent pieces as one byte buffer. Only size and data
are inspected by Replay. The field must end within the first piece. -/
def joined (a b : Contribution) : Contribution :=
  {a with size := a.size+b.size, data := a.data ++ b.data}

theorem pair {c : Case} {a b : Contribution} {other : ByteArray} {r : Nat}
    (run : Replay c (joined a b) p off) (ends : off+4 ≤ a.size)
    (left : a.data.size = a.size) (right : b.data.size = b.size)
    (src : raw.extract q (q+a.size) = a.data)
    (dst : other.extract r (r+b.size) = b.data) :
    Retained c.bytes raw p q a.size [(off,4)] ∧
    Retained c.bytes other (p+a.size) r b.size [] := by
  have len : a.data.data.size = a.size := left
  constructor
  · intro j lt clear
    have h := gap run j (show j < a.size+b.size by omega) ((outside j off).mp clear)
    simp only [joined,ByteArray.data_append,Array.getElem?_append,len,ite_eq_left lt] at h
    rw [h,slice left src lt]
    have inside : j < a.data.data.size := by omega
    exact ⟨_,Array.getElem?_eq_getElem inside,Array.getElem?_eq_getElem inside⟩
  · intro j lt _
    have h := gap run (a.size+j) (show a.size+j < a.size+b.size by omega) (.inr (by omega))
    simp only [joined,ByteArray.data_append,Array.getElem?_append,len,
      ite_eq_right (show ¬ a.size+j < a.size by omega),Nat.add_sub_cancel_left] at h
    rw [Nat.add_assoc,h,slice right dst lt]
    have inside : j < b.data.data.size := show j < b.data.size by omega
    exact ⟨_,Array.getElem?_eq_getElem inside,Array.getElem?_eq_getElem inside⟩

/-- A clean slice may be executable or writable. Neither permission
implies that the loader modifies a byte of this static file. -/
theorem clean {d : ByteArray} (full : d.size = n)
    (input : raw.extract q (q+n) = d) (written : out.extract p (p+n) = d) :
    Retained out raw p q n [] := by
  intro j lt _
  rw [slice full written lt,slice full input lt]
  have inside : j < d.data.size := show j < d.size by omega
  exact ⟨_,Array.getElem?_eq_getElem inside,Array.getElem?_eq_getElem inside⟩

/-- A genuine single-byte change passes exactly at excluded positions.
This also tests the high bytes when the real displacement leaves them zero. -/
theorem edit_iff (good : Retained out raw p q n fields) {i : Nat} (lt : i < n)
    (room : p+i < out.size) {v : UInt8} (different : out.data[p+i]? ≠ some v) :
    Retained (LinkRoutes.store out (p+i,v)) raw p q n fields ↔ Covered fields i := by
  constructor
  · intro edited
    apply Classical.byContradiction
    intro clear
    obtain ⟨x,hx,sx⟩ := good i lt clear
    obtain ⟨y,hy,sy⟩ := edited i lt clear
    have same := Option.some.inj (sx.symm.trans sy)
    have hit : (LinkRoutes.store out (p+i,v)).data[p+i]? = some v := by
      exact Array.getElem?_setIfInBounds_self_of_lt room
    exact different (hx.trans ((congrArg some same).trans (hy.symm.trans hit)))
  · intro covered j bound clear
    obtain ⟨x,hx,sx⟩ := good j bound clear
    have ne : p+i ≠ p+j := fun eq => clear (Nat.add_left_cancel eq ▸ covered)
    exact ⟨x,(Array.getElem?_setIfInBounds_ne ne).trans hx,sx⟩

#print axioms outside
#print axioms patched
#print axioms pair
#print axioms clean
#print axioms edit_iff
end DriverCopyPair
