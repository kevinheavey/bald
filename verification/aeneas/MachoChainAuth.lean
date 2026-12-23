import MachoChainWords
import MachoLinkReloc

/-! The signing scheme that a pointer in an arm64e object asks for. -/
open Aeneas Aeneas.Std Result bald_macho_chain_encoding
namespace MachoChainWords
set_option linter.unusedSimpArgs false

/-- The scheme is the one that the reference reads from the stored word, and the addend is its low half with a sign. -/
theorem decoded (word : Std.U64) : ∃ a d, decode_auth word = ok (a,d) ∧ auth a = MachoLink.Reloc.authOf word.val ∧
    d.val = CoreLink.signed 4 (word.val % 2^32) := by
  have shift (n : Std.I32) (small : 0 ≤ n.val ∧ n.toNat < 64) : word >>> n = ok ⟨word.bv >>> n.toNat⟩ :=
    Straight.shr word n small
  have field (n k : Nat) (m : BitVec 64) (is : m.toNat = 2^k-1) :
      ((word.bv : BitVec 64) >>> n &&& m).toNat = word.val / 2^n % 2^k := by
    rw [OrFields.mask _ m k is,OrFields.high]; rfl
  refine ⟨⟨⟨((word.bv : BitVec 64) >>> 49 &&& 3#64).setWidth 8⟩,⟨((word.bv : BitVec 64) >>> 32 &&& 65535#64).setWidth 16⟩,
    decide ((⟨(word.bv : BitVec 64) >>> 48 &&& 1#64⟩ : Std.U64) = 1#u64)⟩,
    ⟨(((word.bv : BitVec 64) &&& 4294967295#64).setWidth 32).signExtend 64⟩,?_,?_,?_⟩
  · unfold decode_auth
    simp only [shift 49#i32 (by decide),shift 32#i32 (by decide),shift 48#i32 (by decide),lift,bind_ok,core.num.U32.cast_signed]
    rfl
  · have key := field 49 2 3#64 (by decide)
    have diversity := field 32 16 65535#64 (by decide)
    have address := field 48 1 1#64 (by decide)
    simp only [auth,MachoLink.Reloc.authOf,MachoLink.Auth.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · change (((word.bv : BitVec 64) >>> 49 &&& 3#64).setWidth 8).toNat % 4 = _
      rw [BitVec.toNat_setWidth,key]; omega
    · change (((word.bv : BitVec 64) >>> 32 &&& 65535#64).setWidth 16).toNat = _
      rw [BitVec.toNat_setWidth,diversity]; omega
    · rw [← Bool.coe_iff_coe]
      simp only [decide_eq_true_eq,beq_iff_eq,UScalar.eq_equiv]
      change ((word.bv : BitVec 64) >>> 48 &&& 1#64).toNat = 1 ↔ _
      rw [address,Nat.pow_one]
  · change ((((word.bv : BitVec 64) &&& 4294967295#64).setWidth 32).signExtend 64).toInt = _
    rw [BitVec.toInt_signExtend_of_le (by decide),BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,
      OrFields.mask _ _ 32 (by decide)]
    change (if 2 * (word.val % 2^32 % 2^32) < 2^32 then _ else _) = _
    simp only [CoreLink.signed,Nat.mod_mod]
    have : (word.bv : BitVec 64).toNat = word.val := rfl
    split_ifs <;> omega

#print axioms decoded
end MachoChainWords
