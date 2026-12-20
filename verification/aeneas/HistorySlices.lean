import HistoryTail

/-! A comparison of two complete byte intervals is equivalent to
checking every file position in their common half-open range. -/
open Aeneas Aeneas.Std Result history
namespace Evidence

def Within (s : Octets) (r : Span) : Prop :=
  r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length

abbrev readRange (s : Octets) (r : Span) :=
  core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r

theorem get (s : Octets) (r : Span) :
    (readRange s r = ok none ∧ ¬Within s r) ∨
    ∃ t, readRange s r = ok (some t) ∧ Within s r ∧
      t.val = s.val.slice r.start.val r.end.val := by
  change (core.slice.index.SliceIndexRangeUsizeSlice.get r s = ok none ∧ _) ∨
    ∃ t, core.slice.index.SliceIndexRangeUsizeSlice.get r s = ok (some t) ∧ _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split
  · rename_i h
    exact .inr ⟨_,rfl,by simpa [Within] using h,by simp⟩
  · rename_i h
    exact .inl ⟨rfl,by simpa [Within] using h⟩

def Agree (s t : Octets) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → s.val[i]? = t.val[i]?

theorem byteEq (s t : Octets) (a b : Nat)
    (hs : b ≤ s.val.length) (ht : b ≤ t.val.length) :
    s.val.slice a b = t.val.slice a b ↔ Agree s t a b := by
  constructor
  · intro eq i lo hi
    have h := congrArg (fun (xs : List Std.U8) => xs[i-a]?) eq
    rw [List.getElem?_slice _ _ _ _ (by omega),
        List.getElem?_slice _ _ _ _ (by omega),Nat.add_sub_of_le lo] at h
    exact h
  · intro check
    apply List.ext_getElem?
    intro i
    by_cases fit : a + i < b
    · rw [List.getElem?_slice _ _ _ _ (by omega),List.getElem?_slice _ _ _ _ (by omega)]
      exact check _ (by omega) fit
    · rw [List.getElem?_eq_none (by rw [List.slice_length]; omega),
          List.getElem?_eq_none (by rw [List.slice_length]; omega)]

def Matches (s t : Octets) (r : Span) : Prop :=
  Within s r ∧ Within t r ∧ Agree s t r.start.val r.end.val

theorem sameRange (s t : Octets) (r : Span) (x y : Octets)
    (sx : Within s r) (ty : Within t r)
    (xval : x.val = s.val.slice r.start.val r.end.val)
    (yval : y.val = t.val.slice r.start.val r.end.val) :
    y.val = x.val ↔ Matches s t r := by
  rw [eq_comm,xval,yval,byteEq _ _ _ _ sx.2 ty.2]
  simp [Matches,sx,ty]

#print axioms byteEq
end Evidence
