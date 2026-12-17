import RelrGnuHash

/-! Read a symbol name from the dynamic string table. The slice search
contract models memchr on bytes, including an empty suffix. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Names
open decode Reader InPlace Edit

abbrev Text := Slice Std.U8

def nul (x : Std.U8) := decide (x = 0#u8)

private abbrev test := find_byte.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool

private theorem search (s : Text) :
    find_byte 0#u8 s = ok (if s.val.findIdx nul < s.val.length then some (idx (s.val.findIdx nul)) else none) := by
  have eq : relrKey test 0#u8 = nul := by
    funext x
    simp [relrKey, find_byte.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut, nul]
  have total : relrPure test 0#u8 := by
    unfold relrPure
    rw [eq]
    intro x
    rfl
  unfold test at eq total
  simp [find_byte, core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position, total, eq]
  split
  · rename_i found
    simp
    apply UScalar.eq_of_val_eq
    simp [idxVal _ ((List.findIdx_lt_length_of_exists found).le.trans s.property)]
  · simp_all

def read (s : Text) (pos : Std.U32) : Option Text :=
  let xs := s.val.drop pos.val
  let n := xs.findIdx nul
  if h : n < xs.length then
    some (Slice.from (xs.take n) (by have := s.property; simp [xs]; omega))
  else none

theorem readEq (s : Text) (pos : Std.U32) : string s pos = ok (read s pos) := by
  simp only [string, Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from, bind_ok,
    core.result.Result.ok, core.option.Try.branch, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases inside : pos.val ≤ s.val.length
  · simp [inside, Slice.length, search, Slice.drop, read]
    by_cases found : ∃ x ∈ s.val.drop pos.val, nul x = true
    · have lt := List.findIdx_lt_length_of_exists found
      rw [List.length_drop] at lt
      have value := idxVal _ (lt.le.trans (Nat.sub_le _ _ |>.trans s.property))
      simp [found, core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, value, lt.le, lt, List.slice]
    · have no : ¬(s.val.drop pos.val).findIdx nul < (s.val.drop pos.val).length := by
        intro lt
        exact found (List.findIdx_lt_length.mp lt)
      rw [List.length_drop] at no
      simp [found, no]
  · simp [inside, Slice.length, core.option.FromResidual.from_residual,
      read, List.drop_eq_nil_of_le (Nat.le_of_not_ge inside)]

#print axioms readEq
end Relr.Extracted.Changes.Names
