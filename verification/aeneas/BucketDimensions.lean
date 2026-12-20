import BucketIterator

/-! The small table dimensions are the same on either Rust pointer
width. Account for the checked length arithmetic and allocation. -/
open Aeneas Aeneas.Std Result
namespace Evidence.Bucket

theorem subtraction (a b c : Std.Usize) (eq : b.val + c.val = a.val) :
    a - b = ok c := by
  obtain ⟨z,h,e,_⟩ := returned (UScalar.sub_spec (x := a) (y := b) (by omega))
  rw [h]
  exact congrArg ok (UScalar.eq_of_val_eq (by omega))

theorem checkedSub (a b c : Std.Usize) (eq : b.val + c.val = a.val) :
    Std.Usize.checked_sub a b = some c := by
  have h := Std.Usize.checked_sub_bv_spec a b
  cases e : Std.Usize.checked_sub a b with
  | none => rw [e] at h; omega
  | some z =>
    rw [e] at h
    have le := h.1
    have diff := h.2.1
    exact congrArg some (UScalar.eq_of_val_eq (by omega))

theorem startEmpty (n : Std.Usize) (m : Marks) (eq : m.val = List.replicate n.val false) :
    alloc.vec.from_elem_global core.clone.CloneBool false n = ok (alloc.vec.Vec.mk m) := by
  obtain ⟨z,h,e,_⟩ :=
    returned (alloc.vec.from_elem_global_spec core.clone.CloneBool false n (by rfl))
  rw [h]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  simpa only [alloc.vec.Vec.val] using e.trans eq.symm

theorem sameLength (n : Std.Usize) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqUsize)
      (some n) (some n) = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,
    core.cmp.impls.PartialEqUsize.eq]

theorem parts (h : Std.U32) (rest : List Std.U32)
    (fit : (h :: rest).length ≤ Std.Usize.max) :
    core.slice.Slice.split_at (slots (h :: rest) fit) 1#usize =
      ok (headAt h, slots rest (by simp at fit;omega)) := by
  simp [headAt,slots,core.slice.Slice.split_at,Slice.length]

end Evidence.Bucket
