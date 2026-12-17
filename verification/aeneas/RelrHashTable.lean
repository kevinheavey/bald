import RelrCandidates

/-! Byte reads and the ELF64 GNU hash header, including malformed tables. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Gnu
open decode Names Reader InPlace

def word (s : Text) (i : Nat) : Option Std.U32 :=
  if i + 4 ≤ s.val.length then some (scalar (field s i 4)) else none

theorem wordEq (s : Text) (i : Std.Usize) : u32_at s i = ok (word s i.val) := by
  unfold word
  split
  · rename_i h
    obtain ⟨x,run,val⟩ := read32 s i h
    rw [run, ← val, asScalar]
  · rename_i h
    have add := Std.Usize.checked_add_bv_spec i 4#usize
    cases eq : Std.Usize.checked_add i 4#usize with
    | none => simp [u32_at, lift, eq, core.option.Try.branch, core.option.FromResidual.from_residual]
    | some stop =>
      rw [eq] at add
      have v : stop.val = i.val + 4 := by simpa using add.2.1
      simp [u32_at, lift, eq, core.option.Try.branch, core.option.FromResidual.from_residual,
        core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, v, h, Slice.length]

def load (s : Text) (i : Nat) : Result (Option Std.U32) :=
  if i ≤ Std.Usize.max then u32_at s (idx i) else ok none

theorem loadEq (s : Text) (i : Nat) : load s i = ok (word s i) := by
  unfold load
  split
  · rename_i h
    rw [wordEq, idxVal i h]
  · have := s.property
    simp [word, show ¬i+4 ≤ s.val.length by omega]

def filterEnd (s : Text) (i : Nat) : Option Std.U64 :=
  if i + 8 ≤ s.val.length then some (scalar (field s i 8)) else none

theorem filterEndEq (s : Text) (i : Std.Usize) : u64_at s i = ok (filterEnd s i.val) := by
  unfold filterEnd
  split
  · rename_i h
    obtain ⟨x,run,val⟩ := read64 s i h
    rw [run, ← val, asScalar]
  · rename_i h
    have add := Std.Usize.checked_add_bv_spec i 8#usize
    cases eq : Std.Usize.checked_add i 8#usize with
    | none => simp [u64_at, lift, eq, core.option.Try.branch, core.option.FromResidual.from_residual]
    | some stop =>
      rw [eq] at add
      have v : stop.val = i.val + 8 := by simpa using add.2.1
      simp [u64_at, lift, eq, core.option.Try.branch, core.option.FromResidual.from_residual,
        core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, v, h, Slice.length]

-- Room for an ELF64 bloom filter even at the maximum u32 word count.
def Wide := 2^36 ≤ Std.Usize.max

def shape (s : Text) : Option Shape := do
  let b ← word s 0
  let f ← word s 4
  let n ← word s 8
  let k ← word s 12
  if n.val ≥ 1 ∧ 16 + n.val * 8 ≤ s.val.length ∧ b ≠ 0#u32 ∧
      n.val.isPowerOfTwo ∧ k < 64#u32 then some ⟨b,f,n,k⟩ else none

set_option linter.unusedSimpArgs false in
theorem shapeEq (s : Text) (wide : Wide) : Shape.read s = ok (shape s) := by
  unfold Shape.read shape
  simp [wordEq]
  cases a : word s 0 <;> simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  cases b : word s 4 <;> simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  cases c : word s 8 <;> simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  cases d : word s 12 <;> simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  rename_i buckets first n k
  have small : n.val ≤ 4294967295 := by scalar_tac
  unfold Wide at wide
  have cast : (UScalar.cast .Usize n).val = n.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rw [Std.Usize.max_def, Std.Usize.numBits_def] at wide
    omega
  have mul := Std.Usize.checked_mul_bv_spec (UScalar.cast .Usize n) 8#usize
  cases m : Std.Usize.checked_mul (UScalar.cast .Usize n) 8#usize with
  | none => simp [m,cast] at mul; omega
  | some bytes =>
    simp [m,cast] at mul
    have sub := Std.Usize.checked_sub_bv_spec bytes 8#usize
    cases u : Std.Usize.checked_sub bytes 8#usize with
    | none =>
      simp [u] at sub
      have zero : n.val = 0 := by omega
      simp [lift,m,u,core.option.Try.branch,core.option.FromResidual.from_residual,zero]
    | some off =>
      simp [u] at sub
      have add := plusSize 16#usize off (by simp; omega)
      have endPos : (Std.Usize.wrapping_add 16#usize off).val + 8 = 16 + n.val * 8 := by
        rw [add.2]; simp; omega
      have pos : n.val ≥ 1 := by omega
      simp [lift,m,u,core.option.Try.branch,core.option.FromResidual.from_residual,add.1,
        filterEndEq,filterEnd,endPos,pos,core.num.U32.is_power_of_two,UScalar.is_power_of_two,
        core.bool.Bool.then_some]
      split_ifs <;> simp_all

#print axioms shapeEq

end Relr.Extracted.Changes.Gnu
