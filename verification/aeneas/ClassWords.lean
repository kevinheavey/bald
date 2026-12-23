import LayoutBinChunks
import Straight

/-! The three words that hold a section's class between Bald's two binning
passes. Offsets have 64 bits, split over two of the words. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks
namespace ClassWords

/-- The words can hold this class. Other chunk indices are refused before. -/
def Holds : SecClass → Prop
  | .Normal chunk _ => (let c : Std.U32 := chunk; c.val) < 2^32 - 6
  | _ => True

private theorem words (x : Std.U64) :
    ((UScalar.cast .U64 (UScalar.cast .U32 (⟨x.bv >>> 32⟩ : Std.U64) : Std.U32) : Std.U64).bv <<< 32 |||
      (UScalar.cast .U64 (UScalar.cast .U32 x : Std.U32) : Std.U64).bv) = x.bv := by
  change (((x.bv >>> 32).setWidth 32).setWidth 64 <<< 32 ||| (x.bv.setWidth 32).setWidth 64) = x.bv
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
  by_cases low : i < 32
  · simp [low,lt]
  · simp only [low,lt,show i - 32 < 32 by omega,show i - 32 < 64 by omega,show 32 + (i - 32) = i by omega]
    simp

private def low (x : Std.U64) : Std.U32 := UScalar.cast .U32 x
private def high (x : Std.U64) : Std.U32 := UScalar.cast .U32 (⟨x.bv >>> 32⟩ : Std.U64)

private theorem back (x : Std.U64) :
    ((⟨(core.convert.num.FromU64U32.from (high x)).bv <<< 32⟩ : Std.U64) ||| core.convert.num.FromU64U32.from (low x)) = x :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (words x)

-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false in
/-- Reading a class gives back what was written. -/
theorem read_back (c : SecClass) (h : Holds c) : ∃ p, PackedClass.new c = ok p ∧ p.get = ok c := by
  have right : (32#i32 : Std.I32).toNat = 32 := rfl
  have shifts (x : Std.U64) : x >>> 32#i32 = ok (⟨x.bv >>> 32⟩ : Std.U64) ∧
      Std.U64.wrapping_shr x (IScalar.hcast .U32 32#i32) = ⟨x.bv >>> 32⟩ ∧
      x <<< 32#i32 = ok (⟨x.bv <<< 32⟩ : Std.U64) ∧
      Std.U64.wrapping_shl x (IScalar.hcast .U32 32#i32) = ⟨x.bv <<< 32⟩ :=
    ⟨Straight.shr x _ (by decide),Straight.shrU64 x _ (by decide),Straight.shl x _ (by decide),Straight.shlU64 x _ (by decide)⟩
  have small (id : Std.U32) : low (core.convert.num.FromU64U32.from id) = id := by
    apply UScalar.eq_of_val_eq
    simp [low]
  cases c with
  | Merge id =>
    refine ⟨⟨1#u32,low (core.convert.num.FromU64U32.from (id : Std.U32)),high (core.convert.num.FromU64U32.from (id : Std.U32))⟩,?_,?_⟩
    · unfold PackedClass.new FileMergeId.get
      simp only [bind_ok,lift,shifts]
      rfl
    · unfold PackedClass.get FileMergeId.from_u32
      change (do let fmi ← ok _; ok (SecClass.Merge fmi)) = _
      rw [small]
      exact Straight.pass rfl _
  | Normal chunk rel =>
    change Std.U32 at chunk
    replace h : chunk.val < 2^32 - 6 := h
    obtain ⟨top,cut,cut',tv⟩ := Straight.minus32 core.num.U32.MAX 5#u32 (by decide)
    obtain ⟨code,sum,sum',value⟩ := Straight.plus32 chunk 5#u32 (by scalar_tac)
    replace value : code.val = chunk.val + 5 := by simpa using value
    obtain ⟨old,sub,sub',ov⟩ := Straight.minus32 code 5#u32 (by scalar_tac)
    have same : old = chunk := UScalar.eq_of_val_eq (by scalar_tac)
    have less : UScalar.cast .Usize chunk < UScalar.cast .Usize top := by
      have wide : 2^32 ≤ 2^UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)
      have : top.val = 2^32 - 6 := by rw [tv]; rfl
      rw [UScalar.lt_equiv,UScalar.cast_val_eq,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨⟨code,low rel,high rel⟩,?_,?_⟩
    · unfold PackedClass.new ChunkId.get
      simp only [PackedClass.MAX_CHUNKS,PackedClass.NORMAL,bind_ok,lift,cut,cut',sum,sum',shifts,Straight.holds _ less]
      rfl
    · unfold PackedClass.get ChunkId.from_u32
      have few (n : Std.U32) (le : n.val ≤ 4) : code ≠ n := fun e => by rw [e] at value; omega
      split <;> try (rename_i e; exact absurd e (few _ (by decide)))
      subst same
      simp only [PackedClass.NORMAL,sub,sub',bind_ok,lift]
      simp only [shifts,bind_ok]
      rw [back]
  | Dropped =>
    refine ⟨⟨0#u32,low 0#u64,high 0#u64⟩,?_,by unfold PackedClass.get; rfl⟩
    unfold PackedClass.new
    simp only [bind_ok,lift,shifts]
    rfl
  | EhFrame =>
    refine ⟨⟨2#u32,low 0#u64,high 0#u64⟩,?_,by unfold PackedClass.get; rfl⟩
    unfold PackedClass.new
    simp only [bind_ok,lift,shifts]
    rfl
  | Property =>
    refine ⟨⟨3#u32,low 0#u64,high 0#u64⟩,?_,by unfold PackedClass.get; rfl⟩
    unfold PackedClass.new
    simp only [bind_ok,lift,shifts]
    rfl
  | RiscvAttrs =>
    refine ⟨⟨4#u32,low 0#u64,high 0#u64⟩,?_,by unfold PackedClass.get; rfl⟩
    unfold PackedClass.new
    simp only [bind_ok,lift,shifts]
    rfl

#print axioms read_back
end ClassWords
