import RelrReplay

/-! ELF magic, 64-bit class and little-endian encoding, including short inputs. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode

private theorem allEq (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) =
      ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp [ih ys h]
      split <;> simp_all; rfl

private theorem different {n : Std.Usize} (s : Replay.Bytes) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s a = ok (decide (s.val ≠ a.val)) := by
  unfold core.array.equality.SliceArray.ne core.array.equality.SliceArray.eq
  split
  · rename_i h
    rw [allEq _ _ h]
    simp
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

def identityOK (s : Replay.Bytes) : Prop :=
  s.val.take 4 = [127#u8, 69#u8, 76#u8, 70#u8] ∧
  (s.val.drop 4).take 2 = [2#u8, 1#u8]

theorem elfIdentity (s : Replay.Bytes) :
    identify s ⦃ o => o = some () ↔ identityOK s ⦄ := by
  simp [identify, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, core.option.Try.branch,
    core.option.FromResidual.from_residual, core.cmp.impls.PartialEqShared.ne,
    core.array.equality.SharedSliceArray.ne, different, Slice.length, List.slice, identityOK]
  split_ifs <;> simp
  · split_ifs <;> simp_all
  all_goals
    intro first last
    have a := congrArg List.length first
    have b := congrArg List.length last
    simp at a b
    omega

open Replay in
theorem identitySaved (s : Bytes) (q : Edit.Queue) (ok : Allowed s q)
    (h : identityOK s) : identityOK (save s q) := by
  have part (start n : Nat) (low : start + n ≤ 6) :
      ((save s q).val.drop start).take n = (s.val.drop start).take n := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.getElem_take, List.getElem_drop]
    simp at hj
    exact savedByte s q ok (start+i) (.inl (by omega)) (by omega)
  have a := part 0 4 (by decide)
  simp only [List.drop_zero] at a
  rwa [identityOK, a, part 4 2 (by decide)]

#print axioms elfIdentity
end Relr.Extracted
