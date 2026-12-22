import Straight
import ArmA8

/-! The 32-bit Thumb branches which the Cortex-A8 workaround reads and writes. -/
open Aeneas Aeneas.Std Result bald_arm_a8
namespace PageBranch

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Encodings T4 and T1 of B and BL, and T2 of BLX, for the displacement `x`.
Bits 14 and 12 tell them apart. -/
def long (b14 b12 : Bool) (x : BitVec 64) : BitVec 32 :=
  30#5 ++ x.extractLsb' 24 1 ++ x.extractLsb' 12 10 ++ 1#1 ++ BitVec.ofBool b14 ++
    BitVec.ofBool (x.getLsbD 23 == x.getLsbD 24) ++ BitVec.ofBool b12 ++
    BitVec.ofBool (x.getLsbD 22 == x.getLsbD 24) ++ x.extractLsb' 1 11

/-- Encoding T3 of a conditional B. -/
def conditional (cond : BitVec 4) (x : BitVec 64) : BitVec 32 :=
  30#5 ++ x.extractLsb' 20 1 ++ cond ++ x.extractLsb' 12 6 ++ 1#1 ++ 0#1 ++ x.extractLsb' 18 1 ++ 0#1 ++
    x.extractLsb' 19 1 ++ x.extractLsb' 1 11

def format : Branch → BitVec 64 → BitVec 32
  | .B, x => long false true x
  | .Bl, x => long true true x
  | .Blx, x => long true false x
  | .Bcc c, x => conditional (c.bv.extractLsb' 0 4) x

/-- The branch which a word is, from bits 31 to 27, 15, 14, 12 and 25 to 23. -/
def kind (w : BitVec 32) : Option Branch :=
  if w.extractLsb' 27 5 = 30#5 ∧ w.getLsbD 15 then
    if w.getLsbD 14 then some (if w.getLsbD 12 then .Bl else .Blx)
    else if w.getLsbD 12 then some .B
    else if w.extractLsb' 23 3 = 7#3 then none else some (.Bcc ⟨(w >>> 22) &&& 15#32⟩)
  else none

/-- How far each branch goes, either way. -/
def reach : Branch → Int
  | .Bcc _ => 2 ^ 20
  | _ => 2 ^ 24

/-- What a branch at `at_` counts from: BLX rounds down to a word. -/
def origin (k : Branch) (at_ : Std.U64) : BitVec 64 :=
  match k with
  | .Blx => (at_.bv + 4#64) &&& ~~~3#64
  | _ => at_.bv + 4#64

/-- The displacement which the long forms carry, as the decoder joins it. -/
private theorem long_offset (b14 b12 : Bool) (x : BitVec 64) (zero : x.getLsbD 0 = false)
    (sign : ∀ i, 24 ≤ i → i < 64 → x.getLsbD i = x.getLsbD 24) (w : BitVec 32) (is : w = long b14 b12 x) :
    ((((w >>> 26 &&& 1#32) <<< 24 ||| (~~~((w >>> 13 &&& 1#32) ^^^ (w >>> 26 &&& 1#32)) &&& 1#32) <<< 23 |||
      (~~~((w >>> 11 &&& 1#32) ^^^ (w >>> 26 &&& 1#32)) &&& 1#32) <<< 22 ||| (w >>> 16 &&& 1023#32) <<< 12 |||
      (w &&& 2047#32) <<< 1) <<< 7).sshiftRight 7).signExtend 64 = x := by
  have t26 : w.getLsbD 26 = x.getLsbD 24 := by rw [is]; simp only [long,BitVec.getLsbD_append]; simp
  have t13 : w.getLsbD 13 = (x.getLsbD 23 == x.getLsbD 24) := by rw [is]; simp only [long,BitVec.getLsbD_append]; simp
  have t11 : w.getLsbD 11 = (x.getLsbD 22 == x.getLsbD 24) := by rw [is]; simp only [long,BitVec.getLsbD_append]; simp
  have low (j : Nat) (h : j < 11) : w.getLsbD j = x.getLsbD (j + 1) := by
    rw [is]; simp only [long,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    simp [h,Nat.add_comm]
  have mid (j : Nat) (h : j < 10) : w.getLsbD (16 + j) = x.getLsbD (12 + j) := by
    rw [is]; simp only [long,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases j <;> simp
  have low' (j : Nat) (h : j < 11) := low j h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases ext : 24 ≤ i
  · rw [sign i ext hi]
    clear is sign
    simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp [← BitVec.getLsbD_eq_getElem,t26]
  · clear is sign
    simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
    have := mid (i - 12)
    have := low (i - 1)
    interval_cases i <;> simp_all [← BitVec.getLsbD_eq_getElem] <;> cases x.getLsbD 24 <;> simp

/-- The displacement which the conditional form carries. -/
private theorem conditional_offset (c : BitVec 4) (x : BitVec 64) (zero : x.getLsbD 0 = false)
    (sign : ∀ i, 20 ≤ i → i < 64 → x.getLsbD i = x.getLsbD 20) (w : BitVec 32) (is : w = conditional c x) :
    ((((w >>> 26 &&& 1#32) <<< 20 ||| (w >>> 11 &&& 1#32) <<< 19 ||| (w >>> 13 &&& 1#32) <<< 18 |||
      (w >>> 16 &&& 63#32) <<< 12 ||| (w &&& 2047#32) <<< 1) <<< 11).sshiftRight 11).signExtend 64 = x := by
  have t26 : w.getLsbD 26 = x.getLsbD 20 := by rw [is]; simp only [conditional,BitVec.getLsbD_append]; simp
  have t13 : w.getLsbD 13 = x.getLsbD 18 := by rw [is]; simp only [conditional,BitVec.getLsbD_append]; simp
  have t11 : w.getLsbD 11 = x.getLsbD 19 := by rw [is]; simp only [conditional,BitVec.getLsbD_append]; simp
  have low (j : Nat) (h : j < 11) : w.getLsbD j = x.getLsbD (j + 1) := by
    rw [is]; simp only [conditional,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    simp [h,Nat.add_comm]
  have mid (j : Nat) (h : j < 6) : w.getLsbD (16 + j) = x.getLsbD (12 + j) := by
    rw [is]; simp only [conditional,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases j <;> simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases ext : 20 ≤ i
  · rw [sign i ext hi]
    clear is sign
    simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp [← BitVec.getLsbD_eq_getElem,t26]
  · clear is sign
    simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
    have := mid (i - 12)
    have := low (i - 1)
    interval_cases i <;> simp_all [← BitVec.getLsbD_eq_getElem]

private theorem mask (w c : BitVec 32) (h : ∀ k < 32, (c.getLsbD k && !(4160802816#32).getLsbD k) = false) :
    w &&& 4160802816#32 = c ↔ w.getLsbD 31 = c.getLsbD 31 ∧ w.getLsbD 30 = c.getLsbD 30 ∧ w.getLsbD 29 = c.getLsbD 29 ∧
      w.getLsbD 28 = c.getLsbD 28 ∧ w.getLsbD 27 = c.getLsbD 27 ∧ w.getLsbD 15 = c.getLsbD 15 ∧
      w.getLsbD 14 = c.getLsbD 14 ∧ w.getLsbD 12 = c.getLsbD 12 := by
  constructor
  · intro e
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [← e] <;> simp
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := h k hk
    interval_cases k <;> simp_all

theorem branch_kind (w : Std.U32) : branch w = ok (kind w.bv) := by
  have top : w.bv.extractLsb' 27 5 = 30#5 ↔ w.bv.getLsbD 31 = true ∧ w.bv.getLsbD 30 = true ∧ w.bv.getLsbD 29 = true ∧
      w.bv.getLsbD 28 = true ∧ w.bv.getLsbD 27 = false := by
    rw [← BitVec.toNat_inj,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    simp only [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,decide_eq_false_iff_not]
    change _ % 2 ^ 5 = 30 ↔ _
    omega
  have misc : ((w &&& 58720256#u32 : Std.U32) != 58720256#u32) = !decide (w.bv.extractLsb' 23 3 = 7#3) := by
    have : (w &&& 58720256#u32 : Std.U32) = 58720256#u32 ↔ w.bv.extractLsb' 23 3 = 7#3 := by
      rw [UScalar.eq_equiv_bv_eq]
      change w.bv &&& 58720256#32 = 58720256#32 ↔ _
      constructor <;> intro e
      · apply BitVec.eq_of_getLsbD_eq
        intro k hk
        have := congrArg (fun z => z.getLsbD (23 + k)) e
        interval_cases k <;> simpa using this
      · have b0 := congrArg (fun z => z.getLsbD 0) e
        have b1 := congrArg (fun z => z.getLsbD 1) e
        have b2 := congrArg (fun z => z.getLsbD 2) e
        simp at b0 b1 b2
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        interval_cases k <;> simp [b0,b1,b2]
    by_cases e : w.bv.extractLsb' 23 3 = 7#3
    · simp [this.mpr e,e]
    · simp [e,mt this.mp e]
  have is (c : Std.U32) : (w &&& 4160802816#u32 : Std.U32) = c ↔ w.bv &&& 4160802816#32 = c.bv :=
    UScalar.eq_equiv_bv_eq _ _
  have r22 : w >>> 22#i32 = ok ⟨w.bv >>> 22⟩ := Straight.shr w 22#i32 (by decide)
  have r22' : Std.U32.wrapping_shr w (IScalar.hcast .U32 22#i32) = ⟨w.bv >>> 22⟩ := Straight.shrU32 w 22#i32 (by decide)
  rw [branch]
  simp only [lift,bind_ok]
  split
  · rename_i e
    have := (mask _ _ (by decide)).mp ((is _).mp e)
    simp at this
    simp [kind,top,this]
  · rename_i e
    have := (mask _ _ (by decide)).mp ((is _).mp e)
    simp at this
    simp [kind,top,this]
  · rename_i e
    have := (mask _ _ (by decide)).mp ((is _).mp e)
    simp at this
    simp [kind,top,this]
  · rename_i e
    have := (mask _ _ (by decide)).mp ((is _).mp e)
    simp at this
    rw [misc]
    by_cases e : w.bv.extractLsb' 23 3 = 7#3
    · simp [kind,top,this,e]
    · simp only [r22,r22',bind_ok]; simp [kind,top,this,e]; rfl
  · rename_i a b c d
    have na := mt ((is _).trans (mask _ _ (by decide))).mpr a
    have nb := mt ((is _).trans (mask _ _ (by decide))).mpr b
    have nc := mt ((is _).trans (mask _ _ (by decide))).mpr c
    have nd := mt ((is _).trans (mask _ _ (by decide))).mpr d
    simp at na nb nc nd
    unfold kind
    simp only [top]
    split <;> simp_all

private theorem inside (a b v : Std.I64) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      { start := a, «end» := b } v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  have le : core.cmp.impls.PartialOrdI64.le a v = decide (a.val ≤ v.val) := rfl
  have lt : core.cmp.impls.PartialOrdI64.lt v b = decide (v.val < b.val) := rfl
  by_cases h : a.val ≤ v.val <;> simp [core.ops.range.Range.contains,le,lt,h]

private theorem equal (k : Branch) : Branch.Insts.CoreCmpPartialEqBranch.eq k .Blx =
    ok (match k with | .Blx => true | _ => false) := by
  cases k <;> simp [Branch.Insts.CoreCmpPartialEqBranch.eq,Discriminant.read_discriminant,Branch.read_discriminant]

/-- The displacement from a branch at `at_` to `target`. -/
def displacement (k : Branch) (at_ target : Std.U64) : BitVec 64 := target.bv - origin k at_

set_option maxHeartbeats 1000000 in
/-- A branch is written exactly when its target is in reach, in the architecture's own format. -/
theorem encoded (k : Branch) (at_ target : Std.U64) (room : at_.val + 4 ≤ Std.U64.max)
    (cond : ∀ c, k = .Bcc c → c.val < 16) :
    ∃ r, encode k at_ target = ok r ∧
      (r.isSome ↔ -reach k ≤ (displacement k at_ target).toInt ∧ (displacement k at_ target).toInt < reach k) ∧
      ∀ a b, r = some (a,b) → a.bv ++ b.bv = format k (displacement k at_ target) := by
  have add : at_ + 4#u64 = ok ⟨at_.bv + 4#64⟩ := Straight.add _ _ (by scalar_tac)
  have wadd : Std.U64.wrapping_add at_ 4#u64 = ⟨at_.bv + 4#64⟩ := rfl
  have b24 : BRANCH_RANGE = ok 16777216#i64 := by rw [BRANCH_RANGE,Straight.sal _ _ (by decide)]; rfl
  have b20 : (1#i64 <<< 20#i32 : Result Std.I64) = ok 1048576#i64 := by rw [Straight.sal _ _ (by decide)]; rfl
  have w20 : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 20#i32) = 1048576#i64 := by decide
  have n24 : Std.I64.wrapping_neg 16777216#i64 = (-16777216)#i64 := by decide
  have n20 : Std.I64.wrapping_neg 1048576#i64 = (-1048576)#i64 := by decide
  have h24 := Straight.holds _ (show ¬ (16777216#i64 = (-9223372036854775808)#i64) by decide)
  have h20 := Straight.holds _ (show ¬ (1048576#i64 = (-9223372036854775808)#i64) by decide)
  have h64 := Straight.holds _ (show IScalar.hcast .U32 20#i32 < 64#u32 by decide)
  have value (p : Std.U64) : UScalar.hcast .I64 (core.num.U64.wrapping_sub target p) = ⟨target.bv - p.bv⟩ := by
    refine (IScalar.eq_equiv_bv_eq _ _).mpr ?_
    change BitVec.setWidth 64 (target.bv - p.bv) = target.bv - p.bv
    exact BitVec.setWidth_eq _
  rw [encode,equal]
  cases k with
  | Bcc c =>
    have small := cond c rfl
    have high (i : Nat) (lo : 4 ≤ i) : c.bv.getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (n := 2) (by decide) lo))
    simp only [bind_ok,add,wadd,b20,w20,n20,lift,inside,h20,h64,Bool.false_eq_true,ite_false,value,decide_eq_true_eq]
    change ∃ r, (if -1048576 ≤ (displacement (.Bcc c) at_ target).toInt ∧ (displacement (.Bcc c) at_ target).toInt < 1048576
      then _ else _) = ok r ∧ _
    by_cases near : -1048576 ≤ (displacement (.Bcc c) at_ target).toInt ∧ (displacement (.Bcc c) at_ target).toInt < 1048576
    · rw [ite_eq_left near]
      refine ⟨some (_,_),by straight [h64],by simpa [reach] using near,?_⟩
      rintro a b ⟨⟩
      change _ = conditional _ (target.bv - (at_.bv + 4#64))
      generalize target.bv - (at_.bv + 4#64) = x
      unfold conditional
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Straight.bvAnd,Straight.bvOr,Straight.bvCast,Straight.bvHcast,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,← BitVec.getLsbD_eq_getElem,high]
    · rw [ite_eq_right near]
      exact ⟨none,rfl,by simpa [reach] using near,by simp⟩
  | B =>
    simp only [bind_ok,add,wadd,b24,n24,lift,inside,h24,Bool.false_eq_true,ite_false,ite_true,value,decide_eq_true_eq]
    change ∃ r, (if -16777216 ≤ (displacement .B at_ target).toInt ∧ (displacement .B at_ target).toInt < 16777216
      then _ else _) = ok r ∧ _
    by_cases near : -16777216 ≤ (displacement .B at_ target).toInt ∧ (displacement .B at_ target).toInt < 16777216
    · rw [ite_eq_left near]
      refine ⟨some (_,_),by straight [h64],by simpa [reach] using near,?_⟩
      rintro a b ⟨⟩
      change _ = long _ _ (target.bv - (at_.bv + 4#64))
      generalize target.bv - (at_.bv + 4#64) = x
      unfold long
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Straight.bvAnd,Straight.bvOr,Straight.bvXor,Straight.bvNot,Straight.bvCast,Straight.bvHcast,
        BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofBool]
      interval_cases i <;> simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,← BitVec.getLsbD_eq_getElem] <;>
        cases x.getLsbD 24 <;> simp
    · rw [ite_eq_right near]
      exact ⟨none,rfl,by simpa [reach] using near,by simp⟩
  | Bl =>
    simp only [bind_ok,add,wadd,b24,n24,lift,inside,h24,Bool.false_eq_true,ite_false,ite_true,value,decide_eq_true_eq]
    change ∃ r, (if -16777216 ≤ (displacement .Bl at_ target).toInt ∧ (displacement .Bl at_ target).toInt < 16777216
      then _ else _) = ok r ∧ _
    by_cases near : -16777216 ≤ (displacement .Bl at_ target).toInt ∧ (displacement .Bl at_ target).toInt < 16777216
    · rw [ite_eq_left near]
      refine ⟨some (_,_),by straight [h64],by simpa [reach] using near,?_⟩
      rintro a b ⟨⟩
      change _ = long _ _ (target.bv - (at_.bv + 4#64))
      generalize target.bv - (at_.bv + 4#64) = x
      unfold long
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Straight.bvAnd,Straight.bvOr,Straight.bvXor,Straight.bvNot,Straight.bvCast,Straight.bvHcast,
        BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofBool]
      interval_cases i <;> simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,← BitVec.getLsbD_eq_getElem] <;>
        cases x.getLsbD 24 <;> simp
    · rw [ite_eq_right near]
      exact ⟨none,rfl,by simpa [reach] using near,by simp⟩
  | Blx =>
    simp only [bind_ok,add,wadd,b24,n24,lift,inside,h24,Bool.false_eq_true,ite_false,ite_true,value,decide_eq_true_eq]
    change ∃ r, (if -16777216 ≤ (displacement .Blx at_ target).toInt ∧ (displacement .Blx at_ target).toInt < 16777216
      then _ else _) = ok r ∧ _
    by_cases near : -16777216 ≤ (displacement .Blx at_ target).toInt ∧ (displacement .Blx at_ target).toInt < 16777216
    · rw [ite_eq_left near]
      refine ⟨some (_,_),by straight [h64],by simpa [reach] using near,?_⟩
      rintro a b ⟨⟩
      simp only [show ((⟨at_.bv + 4#64⟩ : Std.U64) &&& ~~~3#u64).bv = (at_.bv + 4#64) &&& ~~~3#64 from rfl]
      change _ = long _ _ (target.bv - ((at_.bv + 4#64) &&& ~~~3#64))
      generalize target.bv - ((at_.bv + 4#64) &&& ~~~3#64) = x
      unfold long
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Straight.bvAnd,Straight.bvOr,Straight.bvXor,Straight.bvNot,Straight.bvCast,Straight.bvHcast,
        BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofBool]
      interval_cases i <;> simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,← BitVec.getLsbD_eq_getElem] <;>
        cases x.getLsbD 24 <;> simp
    · rw [ite_eq_right near]
      exact ⟨none,rfl,by simpa [reach] using near,by simp⟩

/-- A displacement in reach is the extension of its low bits. -/
private theorem extended (x : BitVec 64) (n : Nat) (hn : n < 63) (lo : -2 ^ n ≤ x.toInt) (hi' : x.toInt < 2 ^ n) (i : Nat) (hi : n ≤ i)
    (top : i < 64) : x.getLsbD i = x.getLsbD n := by
  have size : (x.sshiftRight n).toInt = 0 ∨ (x.sshiftRight n).toInt = -1 := by
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]
    have pos : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
    push_cast
    by_cases neg : x.toInt < 0
    · right
      have := Int.ediv_neg_of_neg_of_pos neg pos
      have : -1 ≤ x.toInt / 2 ^ n := Int.le_ediv_of_mul_le pos (by omega)
      omega
    · left; exact Int.ediv_eq_zero_of_lt (by omega) hi'
  have bit (j : Nat) (h : n + j < 64) : x.getLsbD (n + j) = (x.sshiftRight n).getLsbD j := by
    rw [BitVec.getLsbD_sshiftRight]; simp [h,show ¬ 64 ≤ j by omega]
  rw [show i = n + (i - n) by omega,bit _ (by omega),show x.getLsbD n = _ from bit 0 (by omega)]
  rcases size with z | z
  · rw [show x.sshiftRight n = 0#64 from BitVec.eq_of_toInt_eq (by rw [z]; rfl)]; simp
  · rw [show x.sshiftRight n = BitVec.allOnes 64 from BitVec.eq_of_toInt_eq (by rw [z]; rfl)]
    rw [BitVec.getLsbD_allOnes,BitVec.getLsbD_allOnes]; simp [show i - n < 64 by omega]

private theorem kind_long (b14 b12 : Bool) (x : BitVec 64) (some_ : (b14 || b12) = true) :
    kind (long b14 b12 x) = some (if b14 then if b12 then .Bl else .Blx else .B) := by
  have top : (long b14 b12 x).extractLsb' 27 5 = 30#5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [long,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp
  have h15 : (long b14 b12 x).getLsbD 15 = true := by simp only [long,BitVec.getLsbD_append]; simp
  have h14 : (long b14 b12 x).getLsbD 14 = b14 := by simp only [long,BitVec.getLsbD_append]; simp
  have h12 : (long b14 b12 x).getLsbD 12 = b12 := by simp only [long,BitVec.getLsbD_append]; simp
  simp only [kind,top,h15,h14,h12]
  cases b14 <;> cases b12 <;> simp_all

private theorem kind_conditional (c : Std.U32) (x : BitVec 64) (small : c.val < 14) :
    kind (conditional (c.bv.extractLsb' 0 4) x) = some (.Bcc c) := by
  have high (i : Nat) (lo : 4 ≤ i) : c.bv.getLsbD i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_trans small (by decide)) (Nat.pow_le_pow_right (n := 2) (by decide) lo))
  generalize e : conditional (c.bv.extractLsb' 0 4) x = w
  have top : w.extractLsb' 27 5 = 30#5 := by
    rw [← e]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [conditional,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp
  have h15 : w.getLsbD 15 = true := by rw [← e]; simp only [conditional,BitVec.getLsbD_append]; simp
  have h14 : w.getLsbD 14 = false := by rw [← e]; simp only [conditional,BitVec.getLsbD_append]; simp
  have h12 : w.getLsbD 12 = false := by rw [← e]; simp only [conditional,BitVec.getLsbD_append]; simp
  have field : w.extractLsb' 23 3 = c.bv.extractLsb' 1 3 := by
    rw [← e]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [conditional,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp
  have legal : c.bv.extractLsb' 1 3 ≠ 7#3 := by
    intro bad
    have := congrArg BitVec.toNat bad
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at this
    change c.val / 2 ^ 1 % 2 ^ 3 = 7 at this
    omega
  have back : (⟨(w >>> 22) &&& 15#32⟩ : Std.U32) = c := by
    refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_
    change (w >>> 22) &&& 15#32 = c.bv
    rw [← e]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [conditional,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp [← BitVec.getLsbD_eq_getElem,high]
  simp only [kind,top,h15,h14,h12,field,legal,back]
  simp

set_option maxHeartbeats 2000000 in
/-- Reading back a branch in either reach gives its kind and target. -/
theorem decoded (k : Branch) (at_ target : Std.U64) (room : at_.val + 4 ≤ Std.U64.max)
    (cond : ∀ c, k = .Bcc c → c.val < 14) (even : at_.val % 2 = 0 ∧ target.val % 2 = 0)
    (near : -reach k ≤ (displacement k at_ target).toInt ∧ (displacement k at_ target).toInt < reach k)
    (w : Std.U32) (is : w.bv = format k (displacement k at_ target)) :
    decode w at_ = ok (some (k,target)) := by
  have add : at_ + 4#u64 = ok ⟨at_.bv + 4#64⟩ := Straight.add _ _ (by scalar_tac)
  have wadd : Std.U64.wrapping_add at_ 4#u64 = ⟨at_.bv + 4#64⟩ := rfl
  have h := Straight.holds True trivial
  have arrive (p : Std.U64) (d : Std.I64) (e : d.bv = target.bv - p.bv) : Std.U64.wrapping_add_signed p d = target := by
    refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_
    rw [Std.U64.wrapping_add_signed,UScalar.wrapping_add_signed_bv_eq]
    change p.bv + d.bv.signExtend 64 = target.bv
    rw [e,BitVec.signExtend_eq,BitVec.add_comm,BitVec.sub_add_cancel]
  have zero : (displacement k at_ target).getLsbD 0 = false := by
    have o : (origin k at_).toNat % 2 = 0 := by
      have base : (at_.bv + 4#64).toNat % 2 = 0 := by
        rw [BitVec.toNat_add]; change (at_.val + 4) % 2 ^ 64 % 2 = 0; omega
      cases k with
      | Blx =>
        have bit : ((at_.bv + 4#64) &&& ~~~3#64).getLsbD 0 = false := by simp
        rw [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at bit
        change ((at_.bv + 4#64) &&& ~~~3#64).toNat % 2 = 0
        omega
      | _ => exact base
    have := (origin k at_).isLt
    rw [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not,displacement,BitVec.toNat_sub]
    change ¬ (2 ^ 64 - (origin k at_).toNat + target.val) % 2 ^ 64 / 2 ^ 0 % 2 = 1
    omega
  have is_ : kind w.bv = some k := by
    rw [is]
    cases k with
    | Bcc c => exact kind_conditional c _ (cond c rfl)
    | _ => exact kind_long _ _ _ (by decide)
  cases k with
  | Bcc c =>
    rw [decode,branch_kind,is_]
    simp only [core.option.Try.branch,bind_ok,equal,add,wadd,Bool.false_eq_true,ite_false,ite_true]
    straight [h]
    refine congrArg (fun z => ok (some (_,z))) (arrive _ _ ?_)
    exact conditional_offset _ _ zero (extended _ 20 (by decide) near.1 near.2) w.bv is
  | B =>
    rw [decode,branch_kind,is_]
    simp only [core.option.Try.branch,bind_ok,equal,add,wadd,Bool.false_eq_true,ite_false,ite_true]
    straight [h]
    refine congrArg (fun z => ok (some (_,z))) (arrive _ _ ?_)
    exact long_offset false true _ zero (extended _ 24 (by decide) near.1 near.2) w.bv is
  | Bl =>
    rw [decode,branch_kind,is_]
    simp only [core.option.Try.branch,bind_ok,equal,add,wadd,Bool.false_eq_true,ite_false,ite_true]
    straight [h]
    refine congrArg (fun z => ok (some (_,z))) (arrive _ _ ?_)
    exact long_offset true true _ zero (extended _ 24 (by decide) near.1 near.2) w.bv is
  | Blx =>
    rw [decode,branch_kind,is_]
    simp only [core.option.Try.branch,bind_ok,equal,add,wadd,Bool.false_eq_true,ite_false,ite_true]
    straight [h]
    refine congrArg (fun z => ok (some (_,z))) (arrive _ _ ?_)
    exact long_offset true false _ zero (extended _ 24 (by decide) near.1 near.2) w.bv is

#print axioms encoded
#print axioms decoded

end PageBranch
