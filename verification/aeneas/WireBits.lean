import WireDigits

open Aeneas Aeneas.Std Result
namespace Wasm.Wire

def shift (n : Std.U64) (i : Nat) : Std.U64 := ⟨n.bv >>> i⟩

theorem shiftVal (n : Std.U64) (i : Nat) : (shift n i).val = n.val / 2^i := by
  rw [← Nat.shiftRight_eq_div_pow]
  exact BitVec.toNat_ushiftRight n.bv i

theorem cut (n : Std.U64) :
    n >>> 7#i32 = ok (shift n 7) ∧
      Std.U64.wrapping_shr n (IScalar.hcast .U32 7#i32) = shift n 7 :=
  ⟨rfl,rfl⟩

theorem advance (n : Std.U64) :
    n >>> 14#i32 = ok (shift n 14) ∧
      Std.U64.wrapping_shr n (IScalar.hcast .U32 14#i32) = shift n 14 :=
  ⟨rfl,rfl⟩

theorem threshold :
    (1#u64 <<< 14#i32 = ok 16384#u64) ∧
      Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 14#i32) = 16384#u64 :=
  ⟨rfl,rfl⟩

theorem liftedThreshold :
    (1#u64 <<< 14#i32 = ok 16384#u64) ∧
      lift (Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 14#i32)) = ok 16384#u64 :=
  ⟨rfl,rfl⟩

private theorem topBit (n : Nat) : (n % 256 ||| 128) = n % 128 + 128 := by
  have add : (128 ||| n % 128) = 128 + n % 128 :=
    (Nat.two_pow_add_eq_or_of_lt (i := 7) (by omega : n % 128 < 2^7) 1).symm
  rw [Nat.or_comm, Nat.add_comm]
  by_cases h : n % 256 < 128
  · rwa [show n % 256 = n % 128 by omega]
  · rw [show n % 256 = 128 + n % 128 by omega, ← add, ← Nat.or_assoc, Nat.or_self, add]

theorem marked (n : Std.U64) :
    (UScalar.cast .U8 n ||| 128#u8) = part n.val true := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or,UScalar.cast_val_eq,partVal]
  exact topBit _

theorem bare (n : Std.U64) (h : n.val < 128) :
    UScalar.cast .U8 n = part n.val false := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,partVal,UScalarTy.U8_numBits_eq]
  simp [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : n.val < 256)]

theorem pair (n : Nat) (large : 16384 ≤ n) :
    leb n = part n true :: part (n / 128) true :: leb (n / 16384) := by
  rw [leb,ite_eq_right (by omega),leb,ite_eq_right (by omega),Nat.div_div_eq_div_mul]

#print axioms marked
#print axioms bare
#print axioms pair

end Wasm.Wire
