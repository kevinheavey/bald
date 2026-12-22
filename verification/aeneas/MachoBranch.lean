import LeFields
import MachoArm

/-! Rewriting an ARM or Thumb branch keeps its meaning. `decode` reads an
instruction as the ARM manual describes it, independently of the linker. -/
open Aeneas Aeneas.Std Result bald_macho_arm
namespace MachoBranch
-- Some steps below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What a branch does: whether it links, the instruction set at its target,
its condition (14 is always) and its offset from the pc. -/
structure Meaning where
  link : Bool
  thumb : Bool
  condition : Nat
  offset : Int

/-- S:I1:I2:imm10:imm11:0. The first halfword is the low one. -/
def thumbField (w : BitVec 32) : BitVec 25 :=
  w.extractLsb' 10 1 ++ ~~~(w.extractLsb' 29 1 ^^^ w.extractLsb' 10 1) ++
    ~~~(w.extractLsb' 27 1 ^^^ w.extractLsb' 10 1) ++ w.extractLsb' 0 10 ++ w.extractLsb' 16 11 ++ 0#1

/-- imm24:0:0, and imm24:H:0 in a BLX. -/
def armField (w : BitVec 32) (exchange : Bool) : BitVec 26 :=
  w.extractLsb' 0 24 ++ (if exchange then w.extractLsb' 24 1 else 0#1) ++ 0#1

/-- BL, BLX and B.W, or B, BL and BLX. Thumb's conditional branch is not one
that the linker rewrites. -/
def decode (thumb : Bool) (w : BitVec 32) : Option Meaning :=
  if thumb then
    if w.getLsbD 11 = false ∧ w.getLsbD 12 ∧ w.getLsbD 13 ∧ w.getLsbD 14 ∧ w.getLsbD 15 ∧ w.getLsbD 31 then
      match w.getLsbD 30, w.getLsbD 28 with
      | true,true => some ⟨true,true,14,(thumbField w).toInt⟩
      | true,false => if w.getLsbD 16 then none else some ⟨true,false,14,(thumbField w).toInt⟩
      | false,true => some ⟨false,true,14,(thumbField w).toInt⟩
      | false,false => none
    else none
  else if w.getLsbD 27 ∧ w.getLsbD 26 = false ∧ w.getLsbD 25 then
    if (w.extractLsb' 28 4).toNat = 15 then some ⟨true,true,14,(armField w true).toInt⟩
    else some ⟨w.getLsbD 24,false,(w.extractLsb' 28 4).toNat,(armField w false).toInt⟩
  else none

/-- The offsets that a branch from `thumb` to `target` code can hold. -/
def fits (thumb target : Bool) (offset : Int) : Prop :=
  let reach : Int := if thumb then 2 ^ 24 else 2 ^ 25;
  -reach ≤ offset ∧ offset < reach ∧ offset % (if target then 2 else 4) = 0

instance (thumb target : Bool) (offset : Int) : Decidable (fits thumb target offset) :=
  by unfold fits; infer_instance

/-! Reading an offset back. -/

theorem read_thumb (w : Std.U32) : ∃ d, arm_branch_disp w true = ok d ∧ d.val = (thumbField w.bv).toInt := by
  refine ⟨_,by straight [arm_branch_disp,ite_true],?_⟩
  rw [core.convert.num.FromI64I32.from_val_eq]
  refine (congrArg BitVec.toInt (?_ : _ = (thumbField w.bv).signExtend 32)).trans
    (BitVec.toInt_signExtend_of_le (by decide))
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk : k < 32 := hk
  change _ = BitVec.getLsbD (w := 32) _ k
  simp only [thumbField,BitVec.getLsbD_signExtend,BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_append,
    BitVec.getLsbD_not,BitVec.getLsbD_xor,BitVec.getLsbD_extractLsb']
  interval_cases k <;> simp [BitVec.getElem_sshiftRight,BitVec.getMsbD,Bool.xor_comm]

/-! Writing one. -/

/-- A displacement in range is determined by its low bits. -/
private theorem narrow25 (x : Std.I128) (low : -2 ^ 24 ≤ x.val) (high : x.val < 2 ^ 24) :
    (x.bv.setWidth 25).toInt = x.val := by
  have e : x.val = x.bv.toInt := rfl
  have small : x.bv.toNat < 2 ^ 128 := x.bv.isLt
  rw [e] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  change (if 2 * (x.bv.toNat % 2 ^ 25) < 2 ^ 25 then _ else _) = (if 2 * x.bv.toNat < 2 ^ 128 then _ else _)
  change _ ≤ (if 2 * x.bv.toNat < 2 ^ 128 then _ else _) at low
  change (if 2 * x.bv.toNat < 2 ^ 128 then _ else _) < _ at high
  split_ifs at * <;> omega

private theorem narrow26 (x : Std.I128) (low : -2 ^ 25 ≤ x.val) (high : x.val < 2 ^ 25) :
    (x.bv.setWidth 26).toInt = x.val := by
  have e : x.val = x.bv.toInt := rfl
  have small : x.bv.toNat < 2 ^ 128 := x.bv.isLt
  rw [e] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  change (if 2 * (x.bv.toNat % 2 ^ 26) < 2 ^ 26 then _ else _) = (if 2 * x.bv.toNat < 2 ^ 128 then _ else _)
  change _ ≤ (if 2 * x.bv.toNat < 2 ^ 128 then _ else _) at low
  change (if 2 * x.bv.toNat < 2 ^ 128 then _ else _) < _ at high
  split_ifs at * <;> omega

/-- The low bits of an aligned displacement are clear. -/
private theorem residue (x : Std.I128) (m : Nat) (even : ((2 ^ 128 : Nat) : Int) % m = 0) (h : x.val % m = 0) :
    x.bv.toNat % m = 0 := by
  have e : x.val = x.bv.toInt := rfl
  rw [e,BitVec.toInt_eq_toNat_cond] at h
  change (if _ then _ else ((x.bv.toNat : Int) - (2 ^ 128 : Nat))) % (m : Int) = 0 at h
  split_ifs at h
  · exact_mod_cast h
  · rw [Int.sub_emod,even,Int.sub_zero,Int.emod_emod] at h
    exact_mod_cast h

private theorem even (x : Std.I128) (h : x.val % 2 = 0) : x.bv.getLsbD 0 = false := by
  simp [BitVec.getLsbD,Nat.testBit_zero,residue x 2 (by norm_num) h]

private theorem quad (x : Std.I128) (h : x.val % 4 = 0) : x.bv.getLsbD 1 = false := by
  have := residue x 4 (by norm_num) h
  have : x.bv.toNat / 2 % 2 = 0 := by omega
  simp [BitVec.getLsbD,Nat.testBit_succ,Nat.testBit_zero,this]

/-- The word that a rewrite writes, before any check of its range. -/
def encoded (thumb exchange : Bool) (w : BitVec 32) (x : BitVec 128) : BitVec 32 :=
  if thumb then
    (w &&& 0xd000f800#32) ||| (x.extractLsb' 24 1).setWidth 32 <<< 10 ||| (x.extractLsb' 12 10).setWidth 32 |||
      (~~~(x.extractLsb' 23 1 ^^^ x.extractLsb' 24 1)).setWidth 32 <<< 29 |||
      (~~~(x.extractLsb' 22 1 ^^^ x.extractLsb' 24 1)).setWidth 32 <<< 27 ||| (x.extractLsb' 1 11).setWidth 32 <<< 16
  else if exchange then
    (w &&& 0xfe000000#32) ||| (x.extractLsb' 1 1).setWidth 32 <<< 24 ||| (x.extractLsb' 2 24).setWidth 32
  else (w &&& 0xff000000#32) ||| (x.extractLsb' 2 24).setWidth 32

theorem write (w : Std.U32) (thumb exchange : Bool) (d : Std.I128) :
    ∃ r, arm_set_branch_disp w thumb exchange d = ok r ∧
      r = if fits thumb (thumb != exchange) d.val then some ⟨encoded thumb exchange w.bv d.bv⟩ else none := by
  have l24 : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 24#i32) = 16777216#i128 := by decide
  have l25 : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 25#i32) = 33554432#i128 := by decide
  have k24 : 1#i128 <<< 24#i32 = ok 16777216#i128 := by rw [Straight.sal _ _ (by decide)]; rfl
  have k25 : 1#i128 <<< 25#i32 = ok 33554432#i128 := by rw [Straight.sal _ _ (by decide)]; rfl
  have n24 : -. 16777216#i128 = ok (-16777216)#i128 := by rfl
  have n25 : -. 33554432#i128 = ok (-33554432)#i128 := by rfl
  have m24 : Std.I128.wrapping_neg 16777216#i128 = (-16777216)#i128 := by decide
  have m25 : Std.I128.wrapping_neg 33554432#i128 = (-33554432)#i128 := by decide
  have window (a b : Std.I128) : core.ops.range.Range.contains core.cmp.PartialOrdI128 core.cmp.PartialOrdI128
      core.cmp.PartialOrdI128 {start := a, «end» := b} d = ok (decide (a.val ≤ d.val ∧ d.val < b.val)) := by
    by_cases l : a.val ≤ d.val <;>
      simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI128.le,core.cmp.impls.PartialOrdI128.lt,
        IScalar.le_equiv,IScalar.lt_equiv,l]
  have rem (y : Std.I128) (n : Int) (e : y.val = n) (pos : 0 < n) :
      ∃ z, d % y = ok z ∧ (z != 0#i128) = decide (¬ d.val % n = 0) := by
    obtain ⟨z,run,v⟩ := Straight.result (IScalar.rem_spec d (y := y) (by omega))
    refine ⟨z,run,?_⟩
    have : z = 0#i128 ↔ d.val % n = 0 := by
      rw [IScalar.eq_equiv,v,e]
      change Int.tmod _ _ = 0 ↔ _
      rw [← Int.dvd_iff_tmod_eq_zero,Int.dvd_iff_emod_eq_zero]
    by_cases h : z = 0#i128 <;> simp [h,← this]
  obtain ⟨z2,r2,v2⟩ := rem 2#i128 2 rfl (by decide)
  obtain ⟨z4,r4,v4⟩ := rem 4#i128 4 rfl (by decide)
  have low24 : ((-16777216)#i128 : Std.I128).val = -2 ^ 24 := by decide
  have low25 : ((-33554432)#i128 : Std.I128).val = -2 ^ 25 := by decide
  have high24 : (16777216#i128 : Std.I128).val = 2 ^ 24 := by decide
  have high25 : (33554432#i128 : Std.I128).val = 2 ^ 25 := by decide
  have pick (a b : Prop) [Decidable a] [Decidable b] (x y : Std.U32) (same : a → b → x = y) :
      (if decide a = true then if (decide ¬ b) = true then ok none else ok (some x) else ok none) =
        ok (if a ∧ b then some y else none) := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]
    exact same ha hb
  cases thumb <;> cases exchange <;> refine ⟨_,?_,rfl⟩ <;>
    straight [arm_set_branch_disp,l24,l25,k24,k25,n24,n25,m24,m25,window,ite_true,ite_false,Bool.false_eq_true,
      bne_self_eq_false,Bool.true_bne,Bool.false_bne,Bool.not_true,Bool.not_false,r2,r4,v2,v4,low24,low25,high24,high25] <;>
    refine (pick _ _ _ _ fun _ _ => ?_).trans (congrArg ok (if_congr and_assoc rfl rfl)) <;>
    refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;> change BitVec.getLsbD (w := 32) _ k = BitVec.getLsbD (w := 32) _ k <;>
    have hk : k < 32 := hk <;>
    simp only [encoded,ite_true,ite_false,Bool.false_eq_true,Straight.bvAnd,Straight.bvOr,Straight.bvNot,Straight.bvMk,
      Straight.bvHcast] <;>
    interval_cases k <;> simp [BitVec.getElem_signExtend,Bool.xor_comm]

/-- The displacement field of a rewritten instruction. -/
private theorem thumb_encoded (w : BitVec 32) (exchange : Bool) (x : BitVec 128) (zero : x.getLsbD 0 = false) :
    thumbField (encoded true exchange w x) = x.setWidth 25 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [thumbField,encoded,ite_true,BitVec.getLsbD_append,BitVec.getLsbD_not,BitVec.getLsbD_xor,
    BitVec.getLsbD_extractLsb']
  have swap : ∀ a b, (a != (b ^^ a)) = b := by decide
  interval_cases k <;> simp [swap]
  simpa using zero

private theorem arm_encoded (w : BitVec 32) (exchange : Bool) (x : BitVec 128) (zero : x.getLsbD 0 = false)
    (one : exchange = false → x.getLsbD 1 = false) :
    armField (encoded false exchange w x) exchange = x.setWidth 26 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases exchange <;>
    simp only [armField,encoded,ite_true,ite_false,Bool.false_eq_true,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb'] <;>
    interval_cases k <;> simp
  all_goals first | simpa using zero | simpa using one rfl

private theorem thumb_kept (w : BitVec 32) (exchange : Bool) (x : BitVec 128) :
    let v := encoded true exchange w x
    v.getLsbD 11 = w.getLsbD 11 ∧ v.getLsbD 12 = w.getLsbD 12 ∧ v.getLsbD 13 = w.getLsbD 13 ∧
    v.getLsbD 14 = w.getLsbD 14 ∧ v.getLsbD 15 = w.getLsbD 15 ∧ v.getLsbD 31 = w.getLsbD 31 ∧
    v.getLsbD 30 = w.getLsbD 30 ∧ v.getLsbD 28 = w.getLsbD 28 ∧ v.getLsbD 16 = x.getLsbD 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [encoded]

private theorem arm_kept (w : BitVec 32) (exchange : Bool) (x : BitVec 128) :
    let v := encoded false exchange w x
    v.getLsbD 27 = w.getLsbD 27 ∧ v.getLsbD 26 = w.getLsbD 26 ∧ v.getLsbD 25 = w.getLsbD 25 ∧
    v.extractLsb' 28 4 = w.extractLsb' 28 4 ∧ (exchange = false → v.getLsbD 24 = w.getLsbD 24) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases exchange <;> simp [encoded]
  · cases exchange <;> simp [encoded]
  · cases exchange <;> simp [encoded]
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> cases exchange <;> simp [encoded]
  · rintro rfl; simp [encoded]

private theorem fitting {thumb target : Bool} {d : Std.I128} (fit : fits thumb target d.val) :
    d.bv.getLsbD 0 = false ∧ (target = false → d.bv.getLsbD 1 = false) := by
  obtain ⟨-,-,aligned⟩ := fit
  refine ⟨even d (by split_ifs at aligned <;> omega),fun arm => quad d ?_⟩
  simpa [arm] using aligned

/-- An offset is written into a Thumb opcode that has the right bits. -/
private theorem thumb_offset (o : Std.U32) (link target : Bool) (d : Std.I128) (some_ : link || target)
    (bits : o.bv.getLsbD 11 = false ∧ o.bv.getLsbD 12 ∧ o.bv.getLsbD 13 ∧ o.bv.getLsbD 14 ∧ o.bv.getLsbD 15 ∧ o.bv.getLsbD 31)
    (b30 : o.bv.getLsbD 30 = link) (b28 : o.bv.getLsbD 28 = target) :
    ∃ r, arm_set_branch_disp o true (true != target) d = ok r ∧ (r.isSome ↔ fits true target d.val) ∧
      ∀ v, r = some v → decode true v.bv = some ⟨link,target,14,d.val⟩ := by
  obtain ⟨r,run,is⟩ := write o true (true != target) d
  have mode : (true != (true != target)) = target := by cases target <;> rfl
  rw [mode] at is
  refine ⟨r,run,by rw [is]; split_ifs <;> simp_all,fun v some_v => ?_⟩
  rw [is] at some_v
  split_ifs at some_v with fit
  obtain rfl := Option.some.inj some_v
  obtain ⟨zero,one⟩ := fitting fit
  have value : (thumbField (encoded true (true != target) o.bv d.bv)).toInt = d.val := by
    rw [thumb_encoded _ _ _ zero]; exact narrow25 d fit.1 fit.2.1
  obtain ⟨k11,k12,k13,k14,k15,k31,k30,k28,k16⟩ := thumb_kept o.bv (true != target) d.bv
  change decode true (encoded true (true != target) o.bv d.bv) = _
  simp only [decode,ite_true,k11,k12,k13,k14,k15,k31,k30,k28,k16,bits,b30,b28,value,and_self]
  cases link <;> cases target <;> simp_all

private theorem arm_offset (o : Std.U32) (link target : Bool) (condition : Nat) (d : Std.I128)
    (bits : o.bv.getLsbD 27 ∧ o.bv.getLsbD 26 = false ∧ o.bv.getLsbD 25)
    (same : target = false → o.bv.getLsbD 24 = link ∧ (o.bv.extractLsb' 28 4).toNat = condition ∧ condition ≠ 15)
    (other : target = true → link = true ∧ condition = 14 ∧ (o.bv.extractLsb' 28 4).toNat = 15) :
    ∃ r, arm_set_branch_disp o false (false != target) d = ok r ∧ (r.isSome ↔ fits false target d.val) ∧
      ∀ v, r = some v → decode false v.bv = some ⟨link,target,condition,d.val⟩ := by
  obtain ⟨r,run,is⟩ := write o false (false != target) d
  have mode : (false != target) = target := by cases target <;> rfl
  rw [mode] at is run ⊢
  have mode : (false != target) = target := by cases target <;> rfl
  rw [mode] at is
  refine ⟨r,run,by rw [is]; split_ifs <;> simp_all,fun v some_v => ?_⟩
  rw [is] at some_v
  split_ifs at some_v with fit
  obtain rfl := Option.some.inj some_v
  obtain ⟨zero,one⟩ := fitting fit
  have value : (armField (encoded false target o.bv d.bv) target).toInt = d.val := by
    rw [arm_encoded _ _ _ zero one]; exact narrow26 d fit.1 fit.2.1
  obtain ⟨k27,k26,k25,kc,k24⟩ := arm_kept o.bv target d.bv
  change decode false (encoded false target o.bv d.bv) = _
  simp only [decode,Bool.false_eq_true,ite_false,k27,k26,k25,kc,bits,and_self,ite_true]
  cases target
  · obtain ⟨l,c,no⟩ := same rfl
    simp only [k24 rfl,l,c,no,ite_false,value]
  · obtain ⟨rfl,rfl,c⟩ := other rfl
    simp only [c,ite_true,value]

/-- A branch keeps its link bit and condition when its target moves, also into
the other instruction set. Only an unconditional call can change the
instruction set, and only an offset the instruction holds is written. -/
theorem retarget (w : Std.U32) (thumb target : Bool) (m : Meaning) (is : decode thumb w.bv = some m) (d : Std.I128) :
    ∃ op, branch_opcode w thumb target = ok op ∧
      (op.isSome ↔ thumb = target ∨ m.link ∧ m.condition = 14) ∧
      ∀ o, op = some o → ∃ r, arm_set_branch_disp o thumb (thumb != target) d = ok r ∧
        (r.isSome ↔ fits thumb target d.val) ∧
        ∀ v, r = some v → decode thumb v.bv = some ⟨m.link,target,m.condition,d.val⟩ := by
  cases thumb
  · unfold decode at is
    simp only [Bool.false_eq_true,ite_false] at is
    split at is
    swap; · cases is
    rename_i bits
    have small : w.bv.toNat < 2 ^ 32 := w.bv.isLt
    have field : (w.bv.extractLsb' 28 4).toNat = w.bv.toNat / 2 ^ 28 := by
      rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]; omega
    have bit (k : Nat) : w.bv.getLsbD k = decide (w.bv.toNat / 2 ^ k % 2 = 1) := by
      rw [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
    have b27 := bits.1; have b26 := bits.2.1; have b25 := bits.2.2
    rw [bit,decide_eq_true_eq] at b27 b25
    rw [bit,decide_eq_false_iff_not] at b26
    have top24 : ((⟨w.bv >>> 24⟩ : Std.U32) = 235#u32) ↔ w.bv.getLsbD 24 ∧ (w.bv.extractLsb' 28 4).toNat = 14 := by
      refine (UScalar.eq_equiv _ _).trans ?_
      change (w.bv >>> 24).toNat = 235 ↔ _
      rw [bit,field,decide_eq_true_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      omega
    have top25 : ((⟨w.bv >>> 25⟩ : Std.U32) = 125#u32) ↔ (w.bv.extractLsb' 28 4).toNat = 15 := by
      refine (UScalar.eq_equiv _ _).trans ?_
      change (w.bv >>> 25).toNat = 125 ↔ _
      rw [field,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      omega
    have shift24 : I32.toNat 24#i32 = 24 := rfl
    have shift25 : I32.toNat 25#i32 = 25 := rfl
    cases target
    · by_cases exchange : (w.bv.extractLsb' 28 4).toNat = 15
      · rw [ite_eq_left exchange] at is
        obtain rfl := Option.some.inj is
        refine ⟨some 3942645760#u32,?_,by simp,?_⟩
        · straight [branch_opcode,Bool.false_eq_true,ite_false,shift25,top25,exchange,ite_true]
        · rintro o ⟨⟩
          exact arm_offset _ true false 14 d (by decide) (fun _ => by decide) (by simp)
      · rw [ite_eq_right exchange] at is
        obtain rfl := Option.some.inj is
        refine ⟨some w,?_,by simp,?_⟩
        · straight [branch_opcode,Bool.false_eq_true,ite_false,shift25,top25,exchange]
        · rintro o ⟨⟩
          exact arm_offset w _ false _ d bits (fun _ => ⟨rfl,rfl,exchange⟩) (by simp)
    · have opcode : branch_opcode w false true = ok (if w.bv.getLsbD 24 ∧ (w.bv.extractLsb' 28 4).toNat = 14 ∨
          (w.bv.extractLsb' 28 4).toNat = 15 then some 4194304000#u32 else none) := by
        straight [branch_opcode,Bool.false_eq_true,ite_false,ite_true,shift24,shift25,top24,top25]
        by_cases call : w.bv.getLsbD 24 ∧ (w.bv.extractLsb' 28 4).toNat = 14
        · simp [call,core.bool.Bool.then_some]
        · by_cases exchange : (w.bv.extractLsb' 28 4).toNat = 15 <;>
            simp only [call,exchange,core.bool.Bool.then_some,ite_false,ite_true,false_or,or_self,decide_true,decide_false,
              Bool.false_eq_true,bind_ok,or_true,Nat.reduceEqDiff,and_false]
      refine ⟨_,opcode,?_,?_⟩
      · split at is <;> obtain rfl := Option.some.inj is <;> simp_all
      · intro o found
        split at found
        swap; · cases found
        rename_i legal
        obtain rfl := Option.some.inj found
        have : m.link = true ∧ m.condition = 14 := by
          split at is <;> obtain rfl := Option.some.inj is <;> simp_all
        rw [this.1,this.2]
        exact arm_offset _ true true 14 d (by decide) (by simp) (fun _ => by decide)
  · -- Thumb: bits 31, 30 and 28 select the opcode.
    unfold decode at is
    simp only [ite_true] at is
    split at is
    swap; · cases is
    rename_i bits
    have mask : (w &&& 3489660928#u32 : Std.U32) = ⟨(if w.bv.getLsbD 30 then 0x40000000#32 else 0) |||
        (if w.bv.getLsbD 28 then 0x10000000#32 else 0) ||| 0x80000000#32⟩ := by
      obtain ⟨b11,b12,b13,b14,b15,b31⟩ := bits
      refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_
      change w.bv &&& 3489660928#32 = _
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      cases b30 : w.bv.getLsbD 30 <;> cases b28 : w.bv.getLsbD 28 <;>
        interval_cases k <;> simp_all
    let call : Std.U32 := ⟨w.bv &&& 0xefffffff#32 ||| (if target then 0x10000000#32 else 0)⟩
    have call_bits : call.bv.getLsbD 11 = false ∧ call.bv.getLsbD 12 ∧ call.bv.getLsbD 13 ∧ call.bv.getLsbD 14 ∧
        call.bv.getLsbD 15 ∧ call.bv.getLsbD 31 := by
      obtain ⟨b11,b12,b13,b14,b15,b31⟩ := bits
      cases target <;> simp_all [call]
    have call30 : call.bv.getLsbD 30 = w.bv.getLsbD 30 := by cases target <;> simp [call]
    have call28 : call.bv.getLsbD 28 = target := by cases target <;> simp [call]
    have linked (b30 : w.bv.getLsbD 30) : branch_opcode w true target = ok (some call) := by
      unfold branch_opcode
      simp only [ite_true,lift,bind_ok,mask,b30]
      cases w.bv.getLsbD 28 <;> cases target <;> straight [core.convert.num.FromU32Bool.from,ite_true,ite_false]
    cases b30 : w.bv.getLsbD 30 <;> cases b28 : w.bv.getLsbD 28 <;> simp only [b30,b28] at is
    · cases is
    · obtain rfl := Option.some.inj is
      cases target
      · refine ⟨none,?_,by simp,by simp⟩
        unfold branch_opcode
        simp only [ite_true,lift,bind_ok,mask,b30,b28]
        rfl
      · refine ⟨some w,?_,by simp,?_⟩
        · unfold branch_opcode
          simp only [ite_true,lift,bind_ok,mask,b30,b28]
          rfl
        · rintro o ⟨⟩
          exact thumb_offset w false true d rfl bits b30 b28
    · split at is
      · cases is
      obtain rfl := Option.some.inj is
      refine ⟨some call,linked b30,by simp,?_⟩
      rintro o ⟨⟩
      exact thumb_offset call true target d rfl call_bits (call30.trans b30) call28
    · obtain rfl := Option.some.inj is
      refine ⟨some call,linked b30,by simp,?_⟩
      rintro o ⟨⟩
      exact thumb_offset call true target d rfl call_bits (call30.trans b30) call28

/-- The two bits of a word-aligned address that a mask clears. -/
private theorem aligned (x : Std.I64) : (x.bv &&& ~~~3#64).toInt = x.bv.toInt / 4 * 4 := by
  have h : x.bv &&& ~~~3#64 = (x.bv >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  have n : (x.bv &&& ~~~3#64).toNat = x.bv.toNat / 4 * 4 := by
    rw [h,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    change x.bv.toNat / 4 * 4 % 2 ^ 64 = _
    omega
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toInt_eq_toNat_cond,n]
  change (if 2 * (x.bv.toNat / 4 * 4) < 2 ^ 64 then _ else ((x.bv.toNat / 4 * 4 : Nat) : Int) - (2 ^ 64 : Nat)) =
    (if 2 * x.bv.toNat < 2 ^ 64 then _ else (x.bv.toNat : Int) - (2 ^ 64 : Nat)) / 4 * 4
  split_ifs <;> omega

/-- Thumb's pc is 4 bytes ahead, rounded down to a word when the target is
ARM code. ARM's is 8 bytes ahead. -/
theorem pc (thumb target : Bool) : ∃ bias, branch_bias thumb = ok bias ∧ bias.val = (if thumb then 4 else 8) ∧
    ∀ biased, ∃ p, branch_pc biased thumb target = ok p ∧
      p.val = if thumb && !target then biased.val / 4 * 4 else biased.val := by
  cases thumb
  · exact ⟨8#i64,rfl,rfl,fun biased => ⟨biased,by simp [branch_pc],rfl⟩⟩
  · refine ⟨4#i64,rfl,rfl,fun biased => ?_⟩
    cases target
    · exact ⟨biased &&& ~~~3#i64,by straight [branch_pc,ite_true,ite_false,Bool.false_eq_true],aligned biased⟩
    · exact ⟨biased,by simp [branch_pc],rfl⟩

/-- Only a Thumb tail jump looks up a veneer, because it cannot change the
instruction set. Every other branch goes to the ARM stub. -/
theorem imported {F : Type} (lookup : core.ops.function.FnOnce F Unit (Option Std.U64)) (w : Std.U32) (thumb : Bool)
    (m : Meaning) (is : decode thumb w.bv = some m) (stub : Std.U64) (veneer : F) :
    import_entry lookup w thumb stub veneer =
      if thumb && !m.link then do let entry ← lookup.call_once veneer (); ok (entry,true)
      else ok (some stub,false) := by
  cases thumb
  · simp [import_entry]
  · have tail : is_thumb_tail w = ok (!m.link) := by
      unfold decode at is
      simp only [ite_true] at is
      split at is
      swap; · cases is
      rename_i bits
      have link : m.link = w.bv.getLsbD 30 ∧ (w.bv.getLsbD 30 = false → w.bv.getLsbD 28 = true) := by
        cases b30 : w.bv.getLsbD 30 <;> cases b28 : w.bv.getLsbD 28 <;> simp only [b30,b28] at is
        · cases is
        · obtain rfl := Option.some.inj is; simp
        · split at is
          · cases is
          · obtain rfl := Option.some.inj is; simp
        · obtain rfl := Option.some.inj is; simp
      have same : ((w &&& 3489660928#u32 : Std.U32) = 2415919104#u32) ↔ w.bv.getLsbD 30 = false := by
        refine (UScalar.eq_equiv_bv_eq _ _).trans ?_
        change w.bv &&& 3489660928#32 = 2415919104#32 ↔ _
        constructor
        · intro e
          have := congrArg (BitVec.getLsbD · 30) e
          simpa using this
        · intro b30
          have b28 := link.2 b30
          have b31 := bits.2.2.2.2.2
          apply BitVec.eq_of_getLsbD_eq
          intro k hk
          interval_cases k <;> simp_all
      simp only [is_thumb_tail,lift,bind_ok,same,link.1]
      cases w.bv.getLsbD 30 <;> rfl
    simp only [import_entry,ite_true,tail,bind_ok,Bool.true_and]
    cases m.link <;> rfl

private theorem arm_value (w : BitVec 32) (exchange : Bool) : (armField w exchange).toInt =
    (if w.toNat % 2 ^ 24 < 2 ^ 23 then ((w.toNat % 2 ^ 24 : Nat) : Int) else ((w.toNat % 2 ^ 24 : Nat) : Int) - 2 ^ 24) * 4 +
      ((if exchange then 2 * (w.toNat / 2 ^ 24 % 2) else 0 : Nat) : Int) := by
  have n : (armField w exchange).toNat = w.toNat % 2 ^ 24 * 4 +
      (if exchange then 2 * (w.toNat / 2 ^ 24 % 2) else 0) := by
    have bound (b : BitVec 1) : b.toNat < 2 := b.isLt
    rw [armField,BitVec.toNat_append,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
      ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
    cases exchange <;> simp [Nat.shiftLeft_eq,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] <;> omega
  rw [BitVec.toInt_eq_toNat_cond,n]
  cases exchange <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega

/-- The displacement that the linker reads is the one the manual describes. -/
theorem read (w : Std.U32) (thumb : Bool) (m : Meaning) (is : decode thumb w.bv = some m) :
    ∃ d, arm_branch_disp w thumb = ok d ∧ d.val = m.offset := by
  cases thumb
  swap
  · obtain ⟨d,run,v⟩ := read_thumb w
    refine ⟨d,run,v.trans ?_⟩
    unfold decode at is
    simp only [ite_true] at is
    split at is
    swap; · cases is
    split at is
    · obtain rfl := Option.some.inj is; rfl
    · split at is
      · cases is
      · obtain rfl := Option.some.inj is; rfl
    · obtain rfl := Option.some.inj is; rfl
    · cases is
  unfold decode at is
  simp only [Bool.false_eq_true,ite_false] at is
  split at is
  swap; · cases is
  rename_i bits
  have small : w.bv.toNat < 2 ^ 32 := w.bv.isLt
  have field : (w.bv.extractLsb' 28 4).toNat = w.bv.toNat / 2 ^ 28 := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]; omega
  have bit (k : Nat) : w.bv.getLsbD k = decide (w.bv.toNat / 2 ^ k % 2 = 1) := by
    rw [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
  have b27 := bits.1; have b26 := bits.2.1; have b25 := bits.2.2
  rw [bit,decide_eq_true_eq] at b27 b25
  rw [bit,decide_eq_false_iff_not] at b26
  have top : (w &&& 4261412864#u32 : Std.U32) = 4194304000#u32 ↔ (w.bv.extractLsb' 28 4).toNat = 15 := by
    refine (UScalar.eq_equiv _ _).trans ?_
    change (w.bv &&& 4261412864#32).toNat = 4194304000 ↔ _
    have h : w.bv &&& 4261412864#32 = (w.bv >>> 25) <<< 25 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp
    rw [h,field,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  let base : Std.I64 := core.convert.num.FromI64I32.from ⟨((w.bv <<< 8).setWidth 32).sshiftRight 6⟩
  have base_value : base.val = (armField w.bv false).toInt := by
    refine (core.convert.num.FromI64I32.from_val_eq _).trans ?_
    refine (congrArg BitVec.toInt (?_ : _ = (armField w.bv false).signExtend 32)).trans
      (BitVec.toInt_signExtend_of_le (by decide))
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk : k < 32 := hk
    change BitVec.getLsbD (w := 32) _ k = BitVec.getLsbD (w := 32) _ k
    simp only [armField,Bool.false_eq_true,ite_false,BitVec.getLsbD_signExtend,BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases k <;> simp [BitVec.getElem_sshiftRight,BitVec.getMsbD]
  let half : Std.U32 := ⟨(w.bv >>> 23) &&& 2#32⟩
  have half_value : half.val = 2 * (w.bv.toNat / 2 ^ 24 % 2) := by
    change ((w.bv >>> 23) &&& 2#32).toNat = _
    have h : (w.bv >>> 23) &&& 2#32 = (((w.bv >>> 24) <<< 31) >>> 30) := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp
    rw [h]
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  have bound := arm_value w.bv
  obtain ⟨sum,add,wadd,total⟩ := Straight.plusI64 base (core.convert.num.FromI64U32.from half)
    (by rw [base_value,core.convert.num.FromI64U32.from_val_eq,half_value,bound]; split_ifs <;> omega)
    (by rw [base_value,core.convert.num.FromI64U32.from_val_eq,half_value,bound]; split_ifs <;> omega)
  obtain ⟨same,add0,wadd0,total0⟩ := Straight.plusI64 base 0#i64
    (by rw [base_value,bound]; change _ ≤ _ + (0 : Int); split_ifs <;> omega)
    (by rw [base_value,bound]; change _ + (0 : Int) < _; split_ifs <;> omega)
  split at is <;> rename_i exchange <;> obtain rfl := Option.some.inj is
  · refine ⟨sum,?_,?_⟩
    · straight [arm_branch_disp,Bool.false_eq_true,ite_false,top,exchange,ite_true]
      first | exact add | exact congrArg ok wadd
    · rw [total,base_value,core.convert.num.FromI64U32.from_val_eq,half_value,bound,bound]
      simp
  · refine ⟨same,?_,?_⟩
    · straight [arm_branch_disp,Bool.false_eq_true,ite_false,top,exchange]
      first | exact add0 | exact congrArg ok wadd0
    · rw [total0,base_value]
      exact Int.add_zero _

private theorem second_word (a : Std.Array Std.U8 8#usize) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a {start := 4#usize} = ok (s,back) ∧
      s.val.length = 4 ∧ ∀ t : Slice Std.U8, t.val.length = 4 → (back t).val = a.val.take 4 ++ t.val := by
  have eight : a.val.length = 8 := a.property
  have room : (4#usize : Std.Usize).val ≤ a.to_slice.length := by
    simp [Slice.length,Array.to_slice,eight]
  refine ⟨a.to_slice.drop 4#usize,fun t => a.from_slice (.from (a.to_slice.val.setSlice! (4#usize : Std.Usize).val t.val)
    (by rw [List.length_setSlice!]; exact a.to_slice.property)),?_,?_,?_⟩
  · simp only [core.array.Array.index_mut,core.slice.index.Slice.index_mut,core.ops.index.IndexMutSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,room,ite_true]
    exact Straight.pass rfl _
  · simp [Array.to_slice,eight]
  · intro t four
    dsimp only
    rw [Array.from_slice_val _ _ (by simp [Array.to_slice,eight])]
    simp [Array.to_slice,List.setSlice!,four,eight]

/-- A Thumb tail jump into ARM code goes through a veneer: `bx pc; nop`, which
continues in ARM code 4 bytes on, and an ARM branch to the stub. -/
theorem veneer (address stub : Std.U64) :
    ∃ r, thumb_tail_entry address stub = ok r ∧
      (r.isSome ↔ fits false false ((stub.val : Int) - (address.val + 12))) ∧
      ∀ b, r = some b → b.val.take 4 = [0x78#u8,0x47#u8,0#u8,0xbf#u8] ∧
        decode false (BitVec.ofNat 32 (Stub.unsigned (b.val.drop 4))) =
          some ⟨false,false,14,(stub.val : Int) - (address.val + 12)⟩ := by
  have range : (address.val : Int) < 2 ^ 64 ∧ (stub.val : Int) < 2 ^ 64 := by
    have := address.bv.isLt
    have := stub.bv.isLt
    change (address.bv.toNat : Int) < _ ∧ (stub.bv.toNat : Int) < _
    constructor <;> (norm_cast)
  obtain ⟨x,sub1,wsub1,v1⟩ := Straight.minusI128 (core.convert.num.FromI128U64.from stub)
    (core.convert.num.FromI128U64.from address)
    (by rw [core.convert.num.FromI128U64.from_val_eq,core.convert.num.FromI128U64.from_val_eq]; omega)
    (by rw [core.convert.num.FromI128U64.from_val_eq,core.convert.num.FromI128U64.from_val_eq]; omega)
  rw [core.convert.num.FromI128U64.from_val_eq,core.convert.num.FromI128U64.from_val_eq] at v1
  have twelve : (12#i128 : Std.I128).val = 12 := by decide
  obtain ⟨d,sub2,wsub2,v2⟩ := Straight.minusI128 x 12#i128 (by rw [twelve]; omega) (by rw [twelve]; omega)
  have offset : d.val = (stub.val : Int) - (address.val + 12) := by rw [v2,v1,twelve]; omega
  rw [← offset]
  obtain ⟨r,run,fit,jump⟩ := arm_offset 3925868544#u32 false false 14 d (by decide) (fun _ => by decide) (by simp)
  change arm_set_branch_disp _ false false d = _ at run
  cases r with
  | none =>
    refine ⟨none,?_,fit,by simp⟩
    simp only [thumb_tail_entry,lift,bind_ok,sub1,wsub1,sub2,wsub2,run,core.option.Try.branch,
      core.option.FromResidual.from_residual]
  | some w =>
    have copy (s : Slice Std.U8) (h : s.val.length = 4) :
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s (LeFields.bytes w) = ok (LeFields.bytes w) := by
      obtain ⟨c,run,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
        (LeFields.bytes w) (by change s.val.length = (LeFields.bytes w).val.length; rw [LeFields.bytes_length,h]))
      rw [run,same]
    have made : ∃ b, thumb_tail_entry address stub = ok (some b) ∧
        b.val = [0x78#u8,0x47#u8,0#u8,0xbf#u8] ++ (LeFields.bytes w).val := by
      obtain ⟨s,back,cut,len,put⟩ := second_word (Array.make 8#usize [0x78#u8,0x47#u8,0#u8,0xbf#u8,0#u8,0#u8,0#u8,0#u8])
      refine ⟨back (LeFields.bytes w),?_,(put _ (LeFields.bytes_length w)).trans rfl⟩
      simp only [thumb_tail_entry,lift,bind_ok,sub1,wsub1,sub2,wsub2,run,core.option.Try.branch]
      exact (Straight.pass cut _).trans (Straight.pass (copy s len) _)
    obtain ⟨b,run,bytes⟩ := made
    refine ⟨some b,run,by simpa using fit,?_⟩
    rintro c ⟨⟩
    rw [bytes]
    refine ⟨by simp,?_⟩
    have back : BitVec.ofNat 32 (Stub.unsigned (LeFields.bytes w).val) = w.bv := by
      rw [LeFields.bytes_value]; change BitVec.ofNat 32 w.bv.toNat = _; simp
    simpa [back] using jump w rfl

#print axioms retarget
#print axioms read
#print axioms pc
#print axioms imported
#print axioms veneer
end MachoBranch
