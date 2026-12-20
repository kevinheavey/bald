import PatchColumns

/-! A record is decoded precisely when the tag and its whole field
fit. Checked offset overflow follows the same rejection path. -/
open Aeneas Aeneas.Std Result ControlFlow alloc.vec patch
open Evidence.Field
namespace Wasm.Patch

abbrev Relocs := Vec Reloc

theorem step (body : Data) (s : Slice Record) (i : Nat) (out : Relocs)
    (r : Reloc) (rs : List Record) (tail : s.val.drop i = record r :: rs)
    (room : out.val.length < Std.Usize.max) :
    ∃ next : Relocs, next.val = out.val ++ [r] ∧
      decode_loop.body body ⟨s,i⟩ out = ok
        (if Fits body.val.length r then cont (⟨s,i+1⟩,next) else done none) := by
  obtain ⟨next,push,eq⟩ := returned (Vec.push_spec out r room)
  refine ⟨next,eq,?_⟩
  have off := offset r
  have ind := index r
  have add := addend r
  simp [column] at off ind add
  simp [decode_loop.body,nextItem s i (record r) rs tail,kind,off,ind,add,asArray,lift,
    core.result.Result.ok,core.option.Try.branch,readWord,readSize,select,read32,signed,push]
  by_cases tag : r.kind.val ≤ 27
  · have spec := Std.Usize.checked_add_bv_spec r.offset (width r.kind)
    cases sum : Std.Usize.checked_add r.offset (width r.kind) with
    | none =>
      rw [sum] at spec
      have over : body.val.length < r.offset.val + (width r.kind).val := by
        have cap : body.val.length ≤ Std.Usize.max := Slice.length_ineq body.slice
        omega
      simp [Fits,tag,
        Nat.not_lt.mpr tag,Nat.not_le.mpr over]
    | some stop =>
      rw [sum] at spec
      have exactEnd := spec.2.1
      simp [Fits,tag,Nat.not_lt.mpr tag,exactEnd]
      split <;> rename_i fit
      · rw [ite_eq_right (Nat.not_le.mpr fit)]
      · rw [ite_eq_left (Nat.le_of_not_lt fit)]
  · simp [Fits,tag,Nat.lt_of_not_ge tag]

#print axioms step

end Wasm.Patch
