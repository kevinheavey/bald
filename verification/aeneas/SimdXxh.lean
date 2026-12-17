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

#print axioms accumulation
#print axioms scrambling

end Xxh
