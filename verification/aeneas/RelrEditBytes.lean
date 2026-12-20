import RelrFile
import RelrEncode
import RelrRowPrimitives

/-! The edit queue stores signed addends as raw bits, followed on success
by two tag values and the (possibly empty) encoded table. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

private theorem extend (v : Vec Std.U8) (x : Std.U64)
    (room : v.val.length + 8 ≤ Std.Usize.max) :
    v.extend_from_slice core.clone.CloneU8 (core.num.U64.to_le_bytes x).to_slice
      ⦃ r => bytes r = bytes v ++ octets 8 x.val ⦄ := by
  unfold Vec.extend_from_slice
  split
  · apply WP.spec_bind (List.clone_spec (by intros; rfl))
    intro r eq
    simp [bytes, eq, Array.to_slice, unsigned]
  · rename_i h
    simp [Vec.length, Array.to_slice, Slice.length] at h
    omega

theorem serializeWords (words : Vec Std.U64) (v : Vec Std.U8)
    (room : v.val.length + 8 * words.val.length ≤ Std.Usize.max) :
    EditPlan.finish_loop words v ⦃ out =>
      bytes out = bytes v ++ serialize 8 false (words.val.map UScalar.val) ⦄ := by
  generalize eq : words.val = xs at *
  induction xs generalizing v words with
  | nil =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next (T := Std.U64) words = ok (none, words) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter]
    unfold EditPlan.finish_loop
    rw [loop.eq_1]
    simp [EditPlan.finish_loop.body, stop, alloc.vec.into_iter.IntoIter, serialize]
  | cons x xs ih =>
    have bound := words.property
    rw [eq, List.length_cons] at bound
    rw [List.length_cons] at room
    let tail := Vec.from xs (by omega)
    have next : alloc.vec.into_iter.IteratorIntoIter.next (T := Std.U64) words = ok (some x, tail) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter, tail]
    unfold EditPlan.finish_loop
    rw [loop.eq_1]
    simp only [EditPlan.finish_loop.body, next, alloc.vec.into_iter.IntoIter, lift, bind_ok]
    obtain ⟨r, run, data⟩ := returned (extend v x (by omega))
    have len := congrArg List.length data
    simp [octets] at len
    have rest := ih tail r (by simp [tail]) (by omega)
    simpa [lift, run, data, serialize, order, EditPlan.finish_loop, EditPlan.finish_loop.body,
      alloc.vec.into_iter.IntoIter] using rest

end Relr.Extracted.Edit
