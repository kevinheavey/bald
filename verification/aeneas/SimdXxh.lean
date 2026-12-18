import Lanes

open Aeneas Aeneas.Std Result WP lanes

namespace Xxh

abbrev Block := Array Std.U64 8#usize

/-- XXH3 adds the adjacent word and the product of the two unsigned halves
of the keyed word to each accumulator, modulo 2^64. -/
def stripe (a d s : Block) (j : Nat) : BitVec 64 :=
  let k := d[j]!.bv ^^^ s[j]!.bv
  a[j]!.bv + d[j ^^^ 1]!.bv + (k &&& 0xffffffff#64) * (k >>> 32)

def scrambleWord (x key : BitVec 64) : BitVec 64 :=
  (x ^^^ (x >>> 47) ^^^ key) * 0x9e3779b1#64

private theorem read (a : Block) (i : Std.Usize) (h : i.val < 8) :
    a.index_usize i = ok a[i.val]! := by
  simp [Array.index_usize, h, Array.getElem!_Nat_eq, getElem!_pos]

private theorem productFits (x : Std.U64) :
    (x &&& 4294967295#u64).val * (x.bv >>> 32).toNat ≤ U64.max := by
  have hi : (x.bv >>> 32).toNat ≤ 4294967295 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h : x.bv.toNat < 2^64 := x.bv.isLt
    omega
  have lo : (x &&& 4294967295#u64).val ≤ 4294967295 := by
    rw [UScalar.val_and]
    exact Nat.and_le_right
  exact (Nat.mul_le_mul lo hi).trans (by simp [U64.max, U64.numBits])

theorem accumulation (a d s : Block) :
    accumulate a d s ⦃ r => ∀ i < 8, r[i]!.bv = stripe a d s i ⦄ := by
  unfold accumulate
  apply core.array.from_fn.spec_stateless_getElem! 8#usize _ _
    (fun i (v : Std.U64) => v.bv = stripe a d s i)
  intro i hi
  change i.val < 8 at hi
  have hj : (i ^^^ 1#usize).val < 8 := by
    rw [UScalar.val_xor]
    exact Nat.xor_lt_two_pow (n := 3) hi (by decide)
  have shr (x : Std.U64) : x >>> 32#i32 = ok (⟨x.bv >>> 32⟩ : Std.U64) := by rfl
  simp only [accumulate.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut, read _ i hi,
    read _ _ hj, lift, bind_ok, shr]
  apply spec_bind (U64.mul_bv_spec (x := _ &&& 4294967295#u64) (y := ⟨_⟩) (productFits _))
  intro z hz
  simp only [spec_ok, WP.uncurry', UScalar.val_xor, stripe,
    core.num.U64.wrapping_add, UScalar.wrapping_add, hz.2]
  exact ⟨rfl, rfl⟩

theorem scrambling (a s : Block) :
    scramble a s ⦃ r => ∀ i < 8, r[i]!.bv = scrambleWord a[i]!.bv s[i]!.bv ⦄ := by
  unfold scramble
  apply core.array.from_fn.spec_stateless_getElem! 8#usize _ _
    (fun i (v : Std.U64) => v.bv = scrambleWord a[i]!.bv s[i]!.bv)
  intro i hi
  have shr (x : Std.U64) : x >>> 47#i32 = ok (⟨x.bv >>> 47⟩ : Std.U64) := by rfl
  simp only [scramble.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut, read _ i hi,
    lift, bind_ok, shr]
  apply (spec_ok _).mpr
  exact ⟨rfl, rfl⟩

private theorem wrappedIndex {s first line modulus : Nat}
    (hs : s < modulus) (hf : first + line < modulus) :
    (s + (modulus - first)) % modulus = line ↔ s = first + line := by
  by_cases h : s < first
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show s + (modulus - first) = s - first + modulus by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Given the 64-byte suffix checked by copy_hash, every complete copy line
has a unique stripe before the overlapping final hash stripe. No earlier
stripe can wrap around and select that line. -/
theorem copyCoverage (start stripe size : Std.Usize) (lines line : Nat)
    (fits : start.val + 64 * lines + 64 ≤ size.val) (valid : line < lines) :
    copy_line start stripe ⦃ i =>
      (start.val + 63) / 64 + line < (size.val - 1) / 64 ∧
      (i.val = line ↔ stripe.val = (start.val + 63) / 64 + line) ⦄ := by
  unfold copy_line
  apply spec_bind (core.num.Usize.div_ceil.spec_bounds start 64#usize (by scalar_tac))
  intro first h
  have h64 : (64#usize).val = 64 := by scalar_tac
  rw [h64] at h
  have heq : first.val = (start.val + 63) / 64 := by omega
  simp only [spec_ok, core.num.Usize.wrapping_sub_val_eq, UScalar.size_def, heq]
  refine ⟨by omega, wrappedIndex stripe.hBounds ?_⟩
  exact Nat.lt_trans (show (start.val + 63) / 64 + line < size.val by omega) size.hBounds

#print axioms accumulation
#print axioms scrambling
#print axioms copyCoverage

end Xxh
