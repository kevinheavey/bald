import RelrOctets

/-! Shared byte and iterator facts for the dynamic version tables. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace Relr.Dynamic.Extracted
open Relr.Extracted alloc.vec

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

abbrev bytes (v : Vec Std.U8) := v.val.map UScalar.val

theorem octets16 (x : Std.U16) :
    (core.num.U16.to_le_bytes x).val.map UScalar.val = octets 2 x.val := by
  rw [core.num.U16.to_le_bytes, Array.from_val, List.map_map]
  have h : x.bv.toLEBytes.length = 2 := by simp [BitVec.toLEBytes_length]
  have eq := little x.bv 2 (by decide)
  rw [List.take_of_length_le (Nat.le_of_eq h)] at eq
  exact eq

theorem extend (v : Vec Std.U8) {n : Std.Usize} (a : Std.Array Std.U8 n)
    (room : v.val.length + n.val ≤ Std.Usize.max) :
    v.extend_from_slice core.clone.CloneU8 a.to_slice
      ⦃ r => bytes r = bytes v ++ a.val.map UScalar.val ∧
        r.val.length = v.val.length + n.val ⦄ := by
  unfold Vec.extend_from_slice
  split
  · apply WP.spec_bind (List.clone_spec (by intros; rfl))
    intro r eq
    simp [bytes, eq, Array.to_slice]
  · rename_i h
    simp [Vec.length, Array.to_slice, Slice.length] at h
    omega

abbrev enumerate {α : Type} (s : Slice α) (i : Std.Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α) := ⟨⟨s, i.val⟩, i⟩

abbrev advance {α : Type} :=
  core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorSliceIter α)

theorem stop {α : Type} (s : Slice α) (i : Std.Usize) (h : s.val.drop i.val = []) :
    advance (enumerate s i) = ok (none, enumerate s i) := by
  simp [advance, enumerate, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,
    Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

theorem stepEnum {α : Type} (s : Slice α) (i : Std.Usize) (x : α) (xs : List α)
    (h : s.val.drop i.val = x :: xs) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      advance (enumerate s i) = ok (some (i, x), enumerate s j) ∧
      s.val.drop j.val = xs ∧ (j.val = s.val.length ↔ xs = []) := by
  have len := congrArg List.length h
  simp at len
  have hi : i.val < s.val.length := by omega
  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
  obtain ⟨j, inc, hj⟩ := returned (Usize.add_spec (x := i) (y := 1#usize) (by have := s.property; scalar_tac))
  change j.val = i.val + 1 at hj
  refine ⟨j, inc, hj, ?_, by rw [hj]; exact h.2, ?_⟩
  · simp [advance, enumerate, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next,
      hi, inc, hj]
    exact h.1
  · rw [← List.length_eq_zero_iff]
    omega

theorem put16 (v : Vec Std.U8) (x : Std.U16) (room : v.val.length + 2 ≤ Std.Usize.max) :
    ∃ r, v.extend_from_slice core.clone.CloneU8 (core.num.U16.to_le_bytes x).to_slice = ok r ∧
      bytes r = bytes v ++ octets 2 x.val ∧ r.val.length = v.val.length + 2 := by
  obtain ⟨r, run, data, len⟩ := returned (extend v (core.num.U16.to_le_bytes x) room)
  rw [octets16] at data
  exact ⟨r, run, data, len⟩

theorem put32 (v : Vec Std.U8) (x : Std.U32) (room : v.val.length + 4 ≤ Std.Usize.max) :
    ∃ r, v.extend_from_slice core.clone.CloneU8 (core.num.U32.to_le_bytes x).to_slice = ok r ∧
      bytes r = bytes v ++ octets 4 x.val ∧ r.val.length = v.val.length + 4 := by
  obtain ⟨r, run, data, len⟩ := returned (extend v (core.num.U32.to_le_bytes x) room)
  rw [octets32] at data
  exact ⟨r, run, data, len⟩

end Relr.Dynamic.Extracted
