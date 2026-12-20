import RelrAuthSites

/-! The upper half of the site's old word is opaque. The lower half
decodes to the original signed addend whenever the planner selects it. -/
open Aeneas Aeneas.Std
namespace Relr.Extracted.AuthSites

def combined (w : Std.U64) (v : Std.I64) : Std.U64 :=
  (w &&& 18446744069414584320#u64) |||
    core.convert.num.FromU64U32.from (UScalar.cast .U32 (IScalar.hcast .U64 v))

def finalWord (w : Std.U64) (v : Std.I64) : Std.U64 :=
  if fits v then combined w v else w

def Preserved (w : Std.U64) (v : Std.I64) (x : Std.U64) : Prop :=
  x.bv >>> 32 = w.bv >>> 32 ∧
    if fits v then (x.bv.setWidth 32).toInt = v.val else x = w

private theorem halves (w v : BitVec 64) :
    let x := (w &&& 0xffff_ffff_0000_0000#64) ||| ((v.setWidth 32).setWidth 64)
    x >>> 32 = w >>> 32 ∧ x.setWidth 32 = v.setWidth 32 := by
  have mask : 0xffff_ffff_0000_0000#64 = ~~~((BitVec.allOnes 32).setWidth 64) := by decide
  dsimp only
  rw [mask]
  constructor <;> apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro i hi
  · by_cases h : 32 + i < 64
    · simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [h]
    · have off : w.getLsbD (32 + i) = false := Bool.eq_false_iff.mpr (mt BitVec.lt_of_getLsbD h)
      simp [off, h]
  · simp [hi, show i < 64 by omega]

theorem preserved (w : Std.U64) (v : Std.I64) : Preserved w v (finalWord w v) := by
  unfold Preserved finalWord
  split
  · rename_i h
    have part : (combined w v).bv >>> 32 = w.bv >>> 32 ∧
        (combined w v).bv.setWidth 32 = v.bv.setWidth 32 := by
      change ((w.bv &&& 0xffff_ffff_0000_0000#64) |||
        (((v.bv.signExtend 64).setWidth 32).setWidth 64)) >>> 32 = w.bv >>> 32 ∧
        ((w.bv &&& 0xffff_ffff_0000_0000#64) |||
        (((v.bv.signExtend 64).setWidth 32).setWidth 64)).setWidth 32 = _
      rw [BitVec.signExtend_eq]
      exact halves _ _
    refine ⟨part.1,?_⟩
    rw [part.2, ← BitVec.signExtend_eq_setWidth_of_le _ (by decide),
      BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide)]
    simp only [fits, decide_eq_true_eq] at h
    change v.val.bmod 4294967296 = v.val
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  · exact ⟨rfl,rfl⟩

#print axioms preserved
end Relr.Extracted.AuthSites
