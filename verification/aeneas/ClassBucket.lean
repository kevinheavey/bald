import Straight
import BumpallocClasses
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Size classes of the bump allocator: every request gets the smallest
bucket that holds it, and freeing by bucket size finds the same class. -/
open Aeneas Aeneas.Std Result bald_bumpalloc_classes
namespace ClassBucket
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- `class_of` on natural numbers. -/
def cls (n : Nat) := if n ≤ 2048 then (n+15)/16 else 128 + (Nat.log 2 (n-1) + 1) - 11
/-- `bucket_size` on natural numbers. -/
def bucket (c : Nat) := if c ≤ 128 then c*16 else 2^(c-117)

private theorem least (n L : Nat) (pos : 0 < n) (big : 11 ≤ L) (lim : n ≤ 2^L) :
    0 < cls n ∧ cls n < L + 118 ∧ bucket (cls n - 1) < n ∧ n ≤ bucket (cls n) ∧ bucket (cls n) ≤ 2^L ∧
      cls (bucket (cls n)) = cls n := by
  have base := Nat.pow_le_pow_right (n := 2) (by omega) big
  by_cases h : n ≤ 2048
  · have a : cls n = (n+15)/16 := by simp [cls,h]
    have b : bucket (cls n) = (n+15)/16*16 := by
      rw [bucket,a]
      simp
      omega
    have c : bucket (cls n - 1) = ((n+15)/16-1)*16 := by
      rw [bucket,a]
      simp
      omega
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [b,a,cls]
    split <;> omega
  · obtain ⟨k,hk⟩ : ∃ k, Nat.log 2 (n-1) = k := ⟨_,rfl⟩
    have lo : 2^k ≤ n-1 := hk ▸ Nat.pow_log_le_self 2 (by omega)
    have hi : n-1 < 2^(k+1) := hk ▸ Nat.lt_pow_succ_log_self (by omega) _
    have k0 : 11 ≤ k := by
      by_contra! c
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show k+1 ≤ 11 by omega)
      omega
    have k1 : k < L := by
      by_contra! c
      have := Nat.pow_le_pow_right (n := 2) (by omega) c
      omega
    have a : cls n = k + 118 := by
      simp [cls,h,hk]
      omega
    have b : bucket (cls n) = 2^(k+1) := by
      rw [bucket,a,ite_eq_right (by omega)]
      congr 1
    have c : bucket (cls n - 1) ≤ 2^k := by
      rw [bucket,a]
      split
      · obtain rfl : k = 11 := by omega
        decide
      · apply Nat.pow_le_pow_right <;> omega
    have l := Nat.pow_le_pow_right (n := 2) (by omega) (show k+1 ≤ L by omega)
    have m := Nat.pow_le_pow_right (n := 2) (by omega) (show 12 ≤ k+1 by omega)
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [b,a,cls,ite_eq_right (by omega),Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by omega)]
    omega

private theorem mono {c d : Nat} (h : c ≤ d) : bucket c ≤ bucket d := by
  unfold bucket
  split <;> split
  · omega
  · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 12 ≤ d - 117 by omega)
    omega
  · omega
  · exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem wide : 32 ≤ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits,h]

private theorem shr (x : Std.Usize) : ∃ z, x >>> 4#i32 = ok z ∧
    Std.Usize.wrapping_shr x (IScalar.hcast .U32 4#i32) = z ∧ z.val = x.val / 16 := by
  have w := wide
  refine ⟨⟨x.bv >>> 4⟩,Straight.shr x 4#i32 ⟨by decide,by change 4 < _; omega⟩,?_,?_⟩
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight ?_)
    exact Nat.mod_eq_of_lt (by change 4 < _; omega)
  · change (x.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

private theorem shl (x : Std.Usize) (small : x.val ≤ 128) : ∃ z, x <<< 4#i32 = ok z ∧
    Std.Usize.wrapping_shl x (IScalar.hcast .U32 4#i32) = z ∧ z.val = x.val * 16 := by
  have w := wide
  refine ⟨⟨x.bv <<< 4⟩,Straight.shl x 4#i32 ⟨by decide,by change 4 < _; omega⟩,?_,?_⟩
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft ?_)
    exact Nat.mod_eq_of_lt (by change 4 < _; omega)
  · change (x.bv <<< 4).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega) w))
    change x.val * 16 < 2^32
    omega

private theorem power (s : Std.Usize) (small : s.val < 32) : ∃ z, (1#usize : Std.Usize) <<< s = ok z ∧
    Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 s) = z ∧ z.val = 2^s.val := by
  have w := wide
  have one : (1#usize : Std.Usize).bv.toNat = 1 := by change (1#usize : Std.Usize).val = 1; simp
  refine ⟨⟨(1#usize : Std.Usize).bv <<< s.val⟩,?_,?_,?_⟩
  · change UScalar.shiftLeft _ s.val = _
    simp only [UScalar.shiftLeft,show s.val < UScalarTy.Usize.numBits by omega,ite_true]
    rfl
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#usize : Std.Usize).bv.shiftLeft ?_)
    change (s.bv.setWidth 32).toNat % _ = s.val
    rw [BitVec.toNat_setWidth]
    change s.val % 2^32 % _ = s.val
    rw [Nat.mod_eq_of_lt (show s.val < 2^32 by omega),Nat.mod_eq_of_lt (by omega)]
  · change ((1#usize : Std.Usize).bv <<< s.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,one,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem bitLength (x : Std.Usize) (pos : 0 < x.val) :
    ∃ z, core.num.Usize.BITS - core.num.Usize.leading_zeros x = ok z ∧
      Std.U32.wrapping_sub core.num.Usize.BITS (core.num.Usize.leading_zeros x) = z ∧
      z.val = Nat.log 2 x.val + 1 := by
  have top : Nat.log 2 x.val < UScalarTy.Usize.numBits := Nat.log_lt_of_lt_pow (by omega) x.bv.isLt
  have few : UScalarTy.Usize.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits,h]
  have zeros : (core.num.Usize.leading_zeros x).val = UScalarTy.Usize.numBits - Nat.log 2 x.val - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
    have nz : x.bv ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      change x.val = _ at this
      simp at this
      omega
    rw [BitVec.toNat_ofNat,BitVec.leadingZeros,ite_eq_right nz]
    change (UScalarTy.Usize.numBits - Nat.log 2 x.val - 1) % 2^32 = _
    omega
  have bits : (core.num.Usize.BITS : Std.U32).val = UScalarTy.Usize.numBits := by simp [core.num.Usize.BITS]
  have run := Straight.sub core.num.Usize.BITS (core.num.Usize.leading_zeros x) (by omega)
  refine ⟨_,run,rfl,?_⟩
  have := UScalar.sub_equiv core.num.Usize.BITS (core.num.Usize.leading_zeros x)
  rw [run] at this
  have := this.2.1
  omega

private theorem class_of_eq (size : Std.Usize) (pos : 0 < size.val) (lim : size.val ≤ 2^30) :
    ∃ c, class_of size = ok c ∧ c.val = cls size.val := by
  have max : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
  rw [class_of]
  split
  · rename_i small
    have small : size.val ≤ 2048 := by scalar_tac
    obtain ⟨i,a,a',iv⟩ := Straight.plusSize size 15#usize (by simp; omega)
    obtain ⟨c,b,b',cv⟩ := shr i
    refine ⟨c,by simp only [a,a',b,b',lift,bind_ok],?_⟩
    rw [cv,iv,cls,ite_eq_left small]
    simp
  · rename_i big
    have big : 2048 < size.val := by scalar_tac
    obtain ⟨i,a,a',iv⟩ := Straight.minusSize size 1#usize (by simp; omega)
    have iv : i.val = size.val - 1 := by simpa using iv
    obtain ⟨n,b,b',nv⟩ := bitLength i (by omega)
    have low : Nat.log 2 i.val < 30 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    have high : 11 ≤ Nat.log 2 i.val := Nat.le_log_of_pow_le (by omega) (by omega)
    have cast : (UScalar.cast .Usize n).val = n.val := by
      change (n.bv.setWidth _).toNat = _
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le n.bv.isLt (Nat.pow_le_pow_right (by omega) wide))
    have steps : STEP_CLASSES.val = 128 := by simp [STEP_CLASSES]
    obtain ⟨j,d,d',jv⟩ := Straight.plusSize STEP_CLASSES (UScalar.cast .Usize n) (by omega)
    obtain ⟨c,e,e',cv⟩ := Straight.minusSize j 11#usize (by simp; omega)
    refine ⟨c,by simp only [a,a',b,b',d,d',e,e',lift,bind_ok],?_⟩
    rw [cv,jv,cast,nv,steps,iv,cls,ite_eq_right (by omega)]
    simp

private theorem bucket_size_eq (c : Std.Usize) (lim : c.val < 148) :
    ∃ b, bucket_size c = ok b ∧ b.val = bucket c.val := by
  have steps : STEP_CLASSES.val = 128 := by simp [STEP_CLASSES]
  rw [bucket_size]
  split
  · rename_i small
    have small : c.val ≤ 128 := by scalar_tac
    obtain ⟨b,a,a',v⟩ := shl c small
    exact ⟨b,by simp only [a,a'],by rw [v,bucket,ite_eq_left small]⟩
  · rename_i big
    have big : 128 < c.val := by scalar_tac
    obtain ⟨i,run,run',v⟩ := Straight.minusSize c 117#usize (by simp; omega)
    have iv : i.val = c.val - 117 := by simpa using v
    obtain ⟨b,a,a',w⟩ := power i (by omega)
    exact ⟨b,by simp only [run,run',a,a',lift,bind_ok],by rw [w,bucket,ite_eq_right (by omega),iv]⟩

/-- `2^L` is the platform's `MAGAZINE_LIMIT`, and `L + 118` its `NCLASS`. -/
theorem least_sufficient_bucket (size : Std.Usize) (pos : 0 < size.val) (L : Nat) (big : 11 ≤ L) (small : L < 30)
    (lim : size.val ≤ 2^L) :
    ∃ c b, class_of size = ok c ∧ 0 < c.val ∧ c.val < L + 118 ∧ bucket_size c = ok b ∧
      size.val ≤ b.val ∧ b.val ≤ 2^L ∧ class_of b = ok c ∧
      ∀ d s, bucket_size d = ok s → d.val < c.val → s.val < size.val := by
  have top := Nat.pow_le_pow_right (n := 2) (by omega) (show L ≤ 30 by omega)
  obtain ⟨c,run,cv⟩ := class_of_eq size pos (by omega)
  obtain ⟨p,q,less,fits,most,same⟩ := least size.val L pos big lim
  rw [← cv] at p q less fits most same
  obtain ⟨b,made,bv⟩ := bucket_size_eq c (by omega)
  rw [← bv] at fits most same
  obtain ⟨e,again,ev⟩ := class_of_eq b (by omega) (by omega)
  have : e = c := UScalar.eq_of_val_eq (by omega)
  subst this
  refine ⟨e,b,run,p,q,made,fits,most,again,?_⟩
  intro d s small lt
  obtain ⟨t,made,tv⟩ := bucket_size_eq d (by omega)
  have : t = s := by simpa [made] using small
  subst this
  have := mono (show d.val ≤ e.val - 1 by omega)
  omega

#print axioms least_sufficient_bucket

end ClassBucket
