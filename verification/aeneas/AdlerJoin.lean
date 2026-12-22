import Straight
import DebugCompress

/-! Two Adler-32 checksums combine into the checksum of the joined bytes, whatever their lengths. -/
open Aeneas Aeneas.Std Result bald_debug_compress
namespace AdlerJoin

set_option linter.unusedSimpArgs false

/-- One byte of RFC 1950's recurrence. -/
def step (s : Nat × Nat) (x : Std.U8) : Nat × Nat :=
  ((s.1 + x.val) % 65521, (s.2 + (s.1 + x.val) % 65521) % 65521)

/-- The checksum of the bytes: `s1` in the low half and `s2` in the high half. -/
def sum (l : List Std.U8) : Nat :=
  let s := l.foldl step (1,0)
  s.1 + s.2 * 65536

def plain : List Std.U8 → Nat
  | [] => 0
  | x :: l => x.val + plain l

def weighted : List Std.U8 → Nat
  | [] => 0
  | x :: l => (l.length + 1) * x.val + weighted l

theorem fold (l : List Std.U8) (a b : Nat) (ha : a < 65521) (hb : b < 65521) :
    l.foldl step (a,b) = ((a + plain l) % 65521, (b + l.length * a + weighted l) % 65521) := by
  induction l generalizing a b with
  | nil => simp [plain,weighted,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  | cons x l ih =>
    rw [List.foldl_cons,step,ih _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),plain,weighted,List.length_cons,Prod.mk.injEq]
    constructor
    · omega
    · have e : l.length * ((a + x.val) % 65521) % 65521 = l.length * (a + x.val) % 65521 := Nat.mul_mod_mod _ _ _
      have f : l.length * (a + x.val) = l.length * a + l.length * x.val := Nat.mul_add _ _ _
      have g : (l.length + 1) * a = l.length * a + a := Nat.succ_mul _ _
      have h : (l.length + 1) * x.val = l.length * x.val + x.val := Nat.succ_mul _ _
      simp only at *
      omega

theorem halves (w : Std.U32) (a b : Nat) (ha : a < 65521) (is : w.val = a + b * 65536) :
    (w &&& 65535#u32).val = a ∧ ∃ h, w >>> 16#i32 = ok h ∧ Std.U32.wrapping_shr w (IScalar.hcast .U32 16#i32) = h ∧ h.val = b := by
  constructor
  · change w.val &&& 65535 = a
    rw [show 65535 = 2 ^ 16 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  · refine ⟨_,Straight.shr (t := .U32) w 16#i32 (by decide),Straight.shrU32 w 16#i32 (by decide),?_⟩
    change (w.bv >>> 16).toNat = b
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change w.val / 2 ^ 16 = b
    omega

/-- Subtract the modulus once if it fits. -/
theorem less (x m : Std.U64) : ∃ y, (if x >= m then x - m else ok x) = ok y ∧ (if x >= m then ok (Std.U64.wrapping_sub x m) else ok x) = ok y ∧
    y.val = if m.val ≤ x.val then x.val - m.val else x.val := by
  by_cases c : m.val ≤ x.val
  · have c' : x >= m := c
    obtain ⟨z,run,wrun,is⟩ := Straight.minus64 x m c
    exact ⟨z,by rw [ite_eq_left c',run],by rw [ite_eq_left c',wrun],by rw [ite_eq_left c,is]⟩
  · have c' : ¬ x >= m := c
    exact ⟨x,ite_eq_right c',ite_eq_right c',by rw [ite_eq_right c]⟩

/-- Subtracting a modulus once or twice reduces a small sum. -/
theorem twoSteps (x y z : Nat) (h : x < 196563) (hy : y = if 65521 ≤ x then x - 65521 else x)
    (hz : z = if 65521 ≤ y then y - 65521 else y) : z = x % 65521 := by
  split_ifs at hy hz <;> omega

theorem threeSteps (x y z : Nat) (h : x < 262084) (hy : y = if 131042 ≤ x then x - 131042 else x)
    (hz : z = if 65521 ≤ y then y - 65521 else y) : z = x % 65521 := by
  split_ifs at hy hz <;> omega

/-- The combined checksum of two runs is the checksum of both together. -/
theorem combined (xs ys : List Std.U8) (first second : Std.U32) (count : Std.Usize)
    (isf : first.val = sum xs) (iss : second.val = sum ys) (isc : count.val = ys.length) :
    ∃ r, adler32_combine first second count = ok r ∧ r.val = sum (xs ++ ys) := by
  have total : sum (xs ++ ys) = (plain xs + plain ys + 1) % 65521 +
      ((xs.length + weighted xs) % 65521 + ys.length * ((1 + plain xs) % 65521) + weighted ys) % 65521 * 65536 := by
    unfold sum
    rw [List.foldl_append,fold xs 1 0 (by decide) (by decide),
      fold ys _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    simp only
    rw [Nat.zero_add,Nat.mul_one]
    omega
  unfold sum at isf iss
  rw [fold _ 1 0 (by decide) (by decide)] at isf iss
  simp only [Nat.zero_add,Nat.mul_one] at isf iss
  generalize ea : (1 + plain xs) % 65521 = a1 at *
  generalize eb : (xs.length + weighted xs) % 65521 = b1 at *
  generalize ec : (1 + plain ys) % 65521 = a2 at *
  generalize ed : (ys.length + weighted ys) % 65521 = b2 at *
  obtain ⟨f1,fh,frun,fwrun,f2⟩ := halves first a1 b1 (by omega) isf
  obtain ⟨s1,sh,srun,swrun,s2⟩ := halves second a2 b2 (by omega) iss
  have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
  have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
  have cnt : (UScalar.cast .U64 count).val = ys.length := by
    rw [← isc]; simp
  let base : Std.U64 := 65521#u64
  have isb : base.val = 65521 := rfl
  have named : adler32_combine.BASE = base := by simp only [adler32_combine.BASE]; rfl
  obtain ⟨rem,r1,isr,_⟩ := Straight.result (UScalar.rem_bv_spec (UScalar.cast .U64 count) (y := base) (by rw [isb]; decide))
  have isr : rem.val = ys.length % 65521 := by rw [isr,cnt,isb]
  have small : rem.val * a1 ≤ 65521 * 65521 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨i2,r2,w2,is2⟩ := Straight.times64 rem (core.convert.num.FromU64U32.from (first &&& 65535#u32)) (by rw [wide,f1]; omega)
  rw [wide,f1] at is2
  obtain ⟨sum2,r3,is3,_⟩ := Straight.result (UScalar.rem_bv_spec i2 (y := base) (by rw [isb]; decide))
  have is3 : sum2.val = ys.length * a1 % 65521 := by rw [is3,is2,isb,isr,Nat.mod_mul_mod]
  obtain ⟨i5,r5,w5,is5⟩ := Straight.plus64 (core.convert.num.FromU64U32.from (second &&& 65535#u32)) base (by rw [wide,s1]; omega)
  rw [wide,s1,isb] at is5
  obtain ⟨i6,r6,w6,is6⟩ := Straight.minus64 i5 1#u64 (by simp; omega)
  have is6 : i6.val = i5.val - 1 := is6
  obtain ⟨sum11,r11,w11,is11⟩ := Straight.plus64 (core.convert.num.FromU64U32.from (first &&& 65535#u32)) i6 (by rw [wide,f1]; omega)
  rw [wide,f1] at is11
  obtain ⟨i11,q1,v1,js1⟩ := Straight.plus64 (core.convert.num.FromU64U32.from fh) (core.convert.num.FromU64U32.from sh) (by rw [wide,wide]; omega)
  rw [wide,wide] at js1
  obtain ⟨i12,q2,v2,js2⟩ := Straight.plus64 i11 base (by omega)
  obtain ⟨i13,q3,v3,js3⟩ := Straight.minus64 i12 rem (by omega)
  obtain ⟨sum21,q4,v4,js4⟩ := Straight.plus64 sum2 i13 (by omega)
  obtain ⟨sum12,l1,m1,ks1⟩ := less sum11 base
  obtain ⟨sum13,l2,m2,ks2⟩ := less sum12 base
  let twice : Std.U64 := ⟨base.bv <<< (1#i32).toNat⟩
  have ist : twice.val = 131042 := by decide
  have t1 : base <<< 1#i32 = ok twice := Straight.shl (t := .U64) base 1#i32 (by decide)
  have t2 : Std.U64.wrapping_shl base (IScalar.hcast .U32 1#i32) = twice := Straight.shlU64 base 1#i32 (by decide)
  obtain ⟨sum22,l3,m3,ks3⟩ := less sum21 twice
  obtain ⟨sum23,l4,m4,ks4⟩ := less sum22 base
  rw [isb] at ks1 ks2 ks4 js2
  rw [ist] at ks3
  have low : sum13.val = (plain xs + plain ys + 1) % 65521 := by
    rw [twoSteps _ _ _ (by omega) ks1 ks2]
    clear ks1 ks2 ks3 ks4
    omega
  have high : sum23.val = (b1 + ys.length * a1 + weighted ys) % 65521 := by
    rw [threeSteps _ _ _ (by omega) ks3 ks4]
    clear ks1 ks2 ks3 ks4 small
    generalize ys.length * a1 = p at *
    omega
  let up : Std.U64 := ⟨sum23.bv <<< (16#i32).toNat⟩
  have u1 : sum23 <<< 16#i32 = ok up := Straight.shl (t := .U64) sum23 16#i32 (by decide)
  have u2 : Std.U64.wrapping_shl sum23 (IScalar.hcast .U32 16#i32) = up := Straight.shlU64 sum23 16#i32 (by decide)
  have isu : up.val = sum23.val * 65536 := by
    change (sum23.bv <<< 16).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change sum23.val * 2 ^ 16 % 2 ^ 64 = _
    omega
  refine ⟨UScalar.cast .U32 (sum13 ||| up),?_,?_⟩
  · simp only [adler32_combine,named,lift,bind_ok,r1,r2,w2,r3,r5,w5,r6,w6,r11,w11,frun,fwrun,srun,swrun,q1,v1,q2,v2,q3,v3,q4,v4,
      l1,m1,l2,m2,t1,t2,l3,m3,l4,m4,u1,u2]
  · have joined : (sum13 ||| up).val = sum13.val + sum23.val * 65536 := by
      change sum13.val ||| up.val = _
      rw [isu,Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega),Nat.add_comm]
    rw [UScalar.cast_val_eq,joined,total,low,high]
    change _ % 2 ^ 32 = _
    omega

#print axioms combined

end AdlerJoin
