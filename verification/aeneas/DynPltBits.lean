import Aeneas

/-! Insertion into a cleared instruction field. The opcode can contain bits
both above and below the destination. -/
open Aeneas Aeneas.Std Result
namespace Relr.Dynamic.PltArch.Extracted

theorem insert (lo bits base arg : Nat)
    (clear : base % 2^(bits+lo) < 2^lo) (fit : arg < 2^bits) :
    base ||| arg * 2^lo = base + arg * 2^lo := by
  let p := 2^(bits+lo)
  let b := base % p
  let high := p * (base / p)
  have small : b < 2^lo := clear
  have below : arg * 2^lo + b < p := by
    have := Nat.mul_le_mul_right (2^lo) (show arg + 1 ≤ 2^bits by omega)
    rw [Nat.add_mul,Nat.one_mul,← Nat.pow_add] at this
    unfold p
    omega
  have parts : base = high + b := by
    exact (Nat.div_add_mod base p).symm
  have rest : b < p := by omega
  calc
    base ||| arg * 2^lo = (high ||| b) ||| arg * 2^lo := by
      rw [← Nat.two_pow_add_eq_or_of_lt rest, ← parts]
    _ = high ||| (arg * 2^lo + b) := by
      rw [Nat.or_assoc, Nat.or_comm b, Nat.mul_comm arg, Nat.two_pow_add_eq_or_of_lt small]
    _ = high + (arg * 2^lo + b) := (Nat.two_pow_add_eq_or_of_lt below _).symm
    _ = base + arg * 2^lo := by omega

theorem insertLow (bits base arg : Nat) (clear : base % 2^bits = 0)
    (fit : arg < 2^bits) : base ||| arg = base + arg := by
  simpa using insert 0 bits base arg (by simp [clear]) fit

theorem right (x : Std.U64) (n : Nat) :
    (x.bv >>> n).toNat = x.val / 2^n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem left (x : Std.U32) (n : Nat) (h : x.val * 2^n < 2^32) :
    (x.bv <<< n).toNat = x.val * 2^n := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

theorem low32 (x : Std.U64) (n : Nat) (hn : n ≤ 32) :
    (UScalar.cast .U32 x).val &&& (2^n-1) = x.val % 2^n := by
  rw [Nat.and_two_pow_sub_one_eq_mod,UScalar.cast_val_eq]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)

theorem signedLow (x : Std.I64) (n : Nat) (hn : n ≤ 32) :
    ((IScalar.hcast .U32 x).val &&& (2^n-1) : Nat) = (x.val % 2^n).toNat := by
  rw [Nat.and_two_pow_sub_one_eq_mod,IScalar.hcast_val_eq]
  change (x.val % 2^32).toNat % 2^n = _
  rw [← Int.toNat_natCast (2^n), ← Int.toNat_emod (by omega) (by positivity)]
  simp only [Int.natCast_pow]
  change (x.val % 2^32 % 2^n).toNat = _
  rw [Int.emod_emod_of_dvd _ (pow_dvd_pow (2 : Int) hn)]

theorem clearBottom (x mask n bits : Nat)
    (low : mask % 2^n = 0) (top : mask / 2^n = 2^bits - 1) :
    x &&& mask = x / 2^n % 2^bits * 2^n := by
  calc
    _ = (x &&& mask) % 2^n + 2^n * ((x &&& mask) / 2^n) := (Nat.mod_add_div _ _).symm
    _ = _ := by
      rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,low,top,Nat.and_two_pow_sub_one_eq_mod]
      simp [Nat.mul_comm]

end Relr.Dynamic.PltArch.Extracted
