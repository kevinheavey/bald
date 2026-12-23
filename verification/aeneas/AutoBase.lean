import PeWritePlan
import Straight
import IteratorStream

/-! GNU ld's `--enable-auto-image-base`. The hash is that of `strhash` in binutils' `ld/emultempl/pep.em`, over the bytes of
the output's name. Everything wraps, at 64 bits or at the width of a 32-bit image's base. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_plan
namespace AutoBase
set_option linter.unusedSimpArgs false

/-- One step of the hash, `hash += c + (c << 17); hash ^= hash >> 2`. -/
def mix (hash c : Nat) : Nat := (hash + (c + c * 2 ^ 17)) % 2 ^ 64 ^^^ (hash + (c + c * 2 ^ 17)) % 2 ^ 64 / 4

/-- The hash of a name, which ends with its length. -/
def strhash (text : List Std.U8) : Nat := mix (text.foldl (fun h c => mix h c.val) 0) text.length

/-- The base for a hash: one of 1,024 places 256 KiB apart in a 32-bit image, or of 131,072 places 64 KiB apart. -/
def base (hash : Nat) (i386 : Bool) (start : Option Std.U64) : Nat :=
  if i386 then (start.elim 0x61500000 (·.val) + hash / 4 % 1024 * 262144) % 2 ^ 32
  else (start.elim 0x1c0000000 (·.val) + hash % 131072 * 65536) % 2 ^ 64

private theorem mask (x n k : Nat) : x * 2 ^ k &&& (2 ^ n - 1) * 2 ^ k = x % 2 ^ n * 2 ^ k := by
  rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_eq,← Nat.shiftLeft_eq,← Nat.shiftLeft_and_distrib,Nat.and_two_pow_sub_one_eq_mod]

private theorem low (x n w : Nat) (h : n ≤ w) : x % 2 ^ w &&& (2 ^ n - 1) = x % 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

theorem base_exact (hash : Std.U64) (i386 : Bool) (start : Option Std.U64) :
    ∃ r, image_base.base_from_hash hash i386 start = ok r ∧ r.val = base hash.val i386 start := by
  have hh : hash.val < 2 ^ 64 := hash.bv.isLt
  unfold image_base.base_from_hash base
  cases i386
  · have sv : (core.option.Option.unwrap_or start 7516192768#u64).val = start.elim 0x1c0000000 (·.val) := by
      cases start <;> rfl
    simp only [Bool.false_eq_true,ite_false,lift,bind_ok,
      Straight.shl _ _ (show 0 ≤ (16#i32 : Std.I32).val ∧ (16#i32 : Std.I32).toNat < UScalarTy.U64.numBits by decide),
      Straight.shlU64 _ _ (show 0 ≤ (16#i32 : Std.I32).val ∧ (16#i32 : Std.I32).toNat < 64 by decide)]
    refine ⟨_,rfl,?_⟩
    have m : ((⟨hash.bv <<< (16#i32 : Std.I32).toNat⟩ : Std.U64) &&& 8589869056#u64).val = hash.val % 131072 * 65536 := by
      change ((hash.bv <<< 16) &&& 8589869056#64).toNat = _
      rw [BitVec.toNat_and,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
      change hash.val * 2 ^ 16 % 2 ^ (48 + 16) &&& (2 ^ 17 - 1) * 2 ^ 16 = hash.val % 2 ^ 17 * 2 ^ 16
      rw [Nat.pow_add,Nat.mul_mod_mul_right,mask,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
    rw [core.num.U64.wrapping_add_val_eq,sv,m,UScalar.size_def]
    rfl
  · have sv : (core.option.Option.unwrap_or start 1632632832#u64).val = start.elim 0x61500000 (·.val) := by
      cases start <;> rfl
    simp only [ite_true,lift,bind_ok,core.num.wrapping.WrappingU32.add,core.num.wrapping.add,
      Straight.shl _ _ (show 0 ≤ (16#i32 : Std.I32).val ∧ (16#i32 : Std.I32).toNat < UScalarTy.U32.numBits by decide),
      Straight.shlU32 _ _ (show 0 ≤ (16#i32 : Std.I32).val ∧ (16#i32 : Std.I32).toNat < 32 by decide)]
    refine ⟨_,rfl,?_⟩
    have m : ((⟨(UScalar.cast .U32 hash).bv <<< (16#i32 : Std.I32).toNat⟩ : Std.U32) &&& 268173312#u32).val = hash.val / 4 % 1024 * 262144 := by
      change ((hash.bv.setWidth 32 <<< 16) &&& 268173312#32).toNat = _
      rw [BitVec.toNat_and,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
      change hash.val % 2 ^ 32 * 2 ^ 16 % 2 ^ (16 + 16) &&& 1023 * 2 ^ 2 * 2 ^ 16 = _
      rw [Nat.pow_add,Nat.mul_mod_mul_right,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
      rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_eq _ 16,← Nat.shiftLeft_and_distrib,Nat.shiftLeft_eq]
      have k : hash.val % 2 ^ 16 &&& 1023 * 2 ^ 2 = hash.val / 4 % 1024 * 4 := by
        change hash.val % 2 ^ 16 &&& (2 ^ 10 - 1) * 2 ^ 2 = hash.val / 2 ^ 2 % 2 ^ 10 * 2 ^ 2
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_mul_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
          Nat.testBit_div_two_pow,Nat.testBit_two_pow_sub_one]
        by_cases a : 2 ≤ i
        · rw [show i - 2 + 2 = i by omega]
          by_cases b : i - 2 < 10
          · simp [a,b,show i < 16 by omega]
          · simp [b]
        · simp [a]
      rw [k]; omega
    rw [core.convert.num.FromU64U32.from_val_eq]
    generalize (⟨(UScalar.cast .U32 hash).bv <<< (16#i32 : Std.I32).toNat⟩ : Std.U32) &&& 268173312#u32 = y at m ⊢
    have cv : (UScalar.cast .U32 (core.option.Option.unwrap_or start 1632632832#u64)).val = start.elim 0x61500000 (·.val) % 2 ^ 32 := by
      rw [UScalar.cast_val_eq,sv]; rfl
    generalize UScalar.cast .U32 (core.option.Option.unwrap_or start 1632632832#u64) = x at cv ⊢
    change (x.bv + y.bv).toNat = _
    rw [BitVec.toNat_add]
    change (x.val + y.val) % 2 ^ 32 = _
    rw [m,cv,Nat.mod_add_mod]

/-- The steps that hash one number, in either overflow mode. -/
private theorem hashed (hash c : Std.U64) (small : c.val < 2 ^ 46) :
    ∃ i n q, c <<< 17#i32 = ok i ∧ Std.U64.wrapping_shl c (IScalar.hcast .U32 17#i32) = i ∧ c + i = ok n ∧
      Std.U64.wrapping_add c i = n ∧ core.num.U64.wrapping_add hash n >>> 2#i32 = ok q ∧
      Std.U64.wrapping_shr (core.num.U64.wrapping_add hash n) (IScalar.hcast .U32 2#i32) = q ∧
      (core.num.U64.wrapping_add hash n ^^^ q).val = mix hash.val c.val := by
  have iv : (⟨c.bv <<< (17#i32 : Std.I32).toNat⟩ : Std.U64).val = c.val * 2 ^ 17 := by
    change (c.bv <<< 17).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by change c.val * 2 ^ 17 < _; omega)
  obtain ⟨n,add,wrap,nv⟩ := Straight.plus64 c ⟨c.bv <<< (17#i32 : Std.I32).toNat⟩ (by rw [iv,U64.max_eq]; omega)
  refine ⟨_,n,_,Straight.shl _ _ (by decide),Straight.shlU64 _ _ (by decide),add,wrap,Straight.shr _ _ (by decide),Straight.shrU64 _ _ (by decide),?_⟩
  have hv : (core.num.U64.wrapping_add hash n).val = (hash.val + (c.val + c.val * 2 ^ 17)) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_add_val_eq,nv,iv,UScalar.size_def]
    rfl
  generalize core.num.U64.wrapping_add hash n = h at *
  change (h.bv ^^^ h.bv >>> 2).toNat = _
  rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mix]
  change h.val ^^^ h.val / 4 = _
  rw [hv]

private theorem looped (s : Slice Std.U8) (short : s.val.length < 2 ^ 46) : ∀ (n i : Nat) (hash len : Std.U64),
    s.val.length - i = n → len.val = i → i ≤ s.val.length →
    ∃ h l, image_base.auto_image_base_loop ⟨s,i⟩ hash len = ok (h,l) ∧
      h.val = (s.val.drop i).foldl (fun h c => mix h c.val) hash.val ∧ l.val = s.val.length := by
  intro n
  induction n with
  | zero =>
    intro i hash len left lv le
    refine ⟨hash,len,?_,by rw [List.drop_eq_nil_of_le (by omega)]; rfl,by omega⟩
    unfold image_base.auto_image_base_loop
    rw [loop.eq_def]
    simp only [image_base.auto_image_base_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < s.len by change ¬ i < s.val.length; omega]
    simp
  | succ n ih =>
    intro i hash len left lv le
    have lt : i < s.val.length := by omega
    have cv := core.convert.num.FromU64U8.from_val_eq s.val[i]
    have byte : s.val[i].val < 256 := by scalar_tac
    obtain ⟨a,b,q,r1,w1,r2,w2,r3,w3,out⟩ := hashed hash (core.convert.num.FromU64U8.from s.val[i]) (by omega)
    obtain ⟨m,inc,inc',mv⟩ := Straight.plus64 len 1#u64 (by change len.val + 1 ≤ _; rw [U64.max_eq]; omega)
    have mv : m.val = len.val + 1 := mv
    obtain ⟨h,l,run,hv,lv'⟩ := ih (i+1) (core.num.U64.wrapping_add hash b ^^^ q) m (by omega) (by omega) (by omega)
    refine ⟨h,l,?_,?_,lv'⟩
    · unfold image_base.auto_image_base_loop at run ⊢
      rw [loop.eq_def]
      have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,lt]
        rfl
      have step : image_base.auto_image_base_loop.body ⟨s,i⟩ hash len =
          ok (.cont (⟨s,i+1⟩,core.num.U64.wrapping_add hash b ^^^ q,m)) := by
        simp only [image_base.auto_image_base_loop.body,next,uncurry,lift,bind_ok,r1,w1,r2,w2,r3,w3,inc,inc']
      simp only [step,bind_ok]
      exact run
    · rw [List.drop_eq_getElem_cons lt,List.foldl_cons,hv,out,cv]

/-- GNU ld's base for an output of any name shorter than 64 TiB. -/
theorem auto_exact (text : Str) (i386 : Bool) (start : Option Std.U64) (short : (text : Slice Std.U8).val.length < 2 ^ 46) :
    ∃ r, image_base.auto_image_base text i386 start = ok r ∧ r.val = base (strhash (text : Slice Std.U8).val) i386 start := by
  obtain ⟨h,l,run,hv,lv⟩ := looped text short _ 0 0#u64 0#u64 rfl rfl (Nat.zero_le _)
  obtain ⟨a,b,q,r1,w1,r2,w2,r3,w3,out⟩ := hashed h l (by omega)
  obtain ⟨r,done,rv⟩ := base_exact (core.num.U64.wrapping_add h b ^^^ q) i386 start
  refine ⟨r,?_,?_⟩
  · unfold image_base.auto_image_base
    refine (Straight.pass (x := (text : Slice Std.U8)) rfl _).trans ?_
    refine (Straight.pass (x := (⟨text,0⟩ : core.slice.iter.Iter Std.U8)) rfl _).trans ?_
    refine (Straight.pass (show image_base.auto_image_base_loop ⟨text,0⟩ 0#u64 0#u64 = _ from run) _).trans ?_
    simp only [uncurry,lift,bind_ok,r1,w1,r2,w2,r3,w3]
    exact done
  · rw [rv,out,hv,lv]; rfl

#print axioms base_exact
#print axioms auto_exact
end AutoBase
