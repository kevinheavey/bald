import Aeneas

/-! The low bit terminates a chain. The two probe pairs share bit
24 and differ in their low probe (6 or 8). -/
open Aeneas Aeneas.Std Result
namespace Evidence.Bucket

def upper (x : Std.U32) : Std.U32 := ⟨x.bv.ushiftRight 1⟩

theorem shiftChain (x : Std.U32) :
    x >>> 1#i32 = ok (upper x) ∧
    Std.U32.wrapping_shr x (IScalar.hcast .U32 1#i32) = upper x := by
  refine ⟨?_,rfl⟩
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_IScalar,UScalar.shiftRight,
    IScalar.toNat,IScalar.ofInt_val_eq,ge_iff_le,(show (0:Int) ≤ 1 by decide),
    Int.reduceToNat,UScalarTy.U32_numBits_eq,Nat.reduceLT,ite_true,upper]

private theorem half (x : Std.U32) : (upper x).val = x.val / 2 := by
  change (x.bv >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem firstChain (x : Std.U32) :
    upper x = upper 177670#u32 ↔ x = 177670#u32 ∨ x = 177671#u32 := by
  constructor
  · intro eq
    have h := congrArg UScalar.val eq
    rw [half,half] at h
    change x.val / 2 = 88835 at h
    by_cases ok : x.val = 177670
    · exact .inl (UScalar.eq_of_val_eq ok)
    exact .inr (UScalar.eq_of_val_eq (show x.val = 177671 by omega))
  · rintro (rfl|rfl) <;> rfl

theorem secondChain (x : Std.U32) :
    upper x = upper 177672#u32 ↔ x = 177672#u32 ∨ x = 177673#u32 := by
  constructor
  · intro eq
    have h := congrArg UScalar.val eq
    rw [half,half] at h
    change x.val / 2 = 88836 at h
    by_cases ok : x.val = 177672
    · exact .inl (UScalar.eq_of_val_eq ok)
    exact .inr (UScalar.eq_of_val_eq (show x.val = 177673 by omega))
  · rintro (rfl|rfl) <;> rfl

abbrev probeA := 16777280#u64
abbrev probeC := 16777472#u64
abbrev probes := 16777536#u64

def has (b mask : Std.U64) : Prop := b &&& mask = mask
instance (b mask : Std.U64) : Decidable (has b mask) := by unfold has; infer_instance

private theorem testUnion {n : Nat} (v m a c : BitVec n)
    (mask : m = a ||| c) (low : m &&& a = a) (high : m &&& c = c) :
    v &&& m = m ↔ v &&& a = a ∧ v &&& c = c := by
  constructor
  · intro h
    have extract (x : BitVec n) (inside : m &&& x = x) :
        v &&& x = x := by
      calc
        _ = v &&& (m &&& x) := by rw [inside]
        _ = x := by rw [← BitVec.and_assoc,h,inside]
    exact ⟨extract _ low, extract _ high⟩
  · rintro ⟨ha,hc⟩
    rw [mask, BitVec.and_or_distrib_left,ha,hc]

theorem bothProbes (b : Std.U64) :
    has b probes ↔ has b probeA ∧ has b probeC := by
  simp only [has,UScalar.eq_equiv_bv_eq,UScalar.bv_and]
  exact testUnion _ _ _ _ rfl rfl rfl

#print axioms bothProbes
end Evidence.Bucket
