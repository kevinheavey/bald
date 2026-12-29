import MachoLoh
import WideInts
import MachoLinkHintAreas

/-! What the words that `bald_macho_loh` puts in place of others mean. -/
open Aeneas Aeneas.Std Result bald_macho_loh
open MachoLink.Meaning (far nothing)
open MachoLink.Reloc (pageOf)
open MachoLink.Image (bits)
namespace MachoHintWords
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem reg (x : Std.U32) : (x &&& 31#u32).val = x.val % 32 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

private theorem down (x : Std.U32) (s : Std.I32) (n : Nat) (is : s.toNat = n) (lo : 0 ≤ s.val) (small : n < 32) :
    ∃ y, x >>> s = ok y ∧ Std.U32.wrapping_shr x (IScalar.hcast .U32 s) = y ∧ y.val = x.val / 2^n := by
  refine ⟨_,Straight.shr x s ⟨lo,by change _ < 32; omega⟩,Straight.shrU32 x s ⟨lo,by omega⟩,?_⟩
  change (x.bv >>> s.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,is]; rfl

theorem from_ (x : Std.U32) : ∃ y, x >>> 5#i32 = ok y ∧ Std.U32.wrapping_shr x (IScalar.hcast .U32 5#i32) = y ∧
    (y &&& 31#u32).val = x.val/32%32 := by
  obtain ⟨y,run,run',is⟩ := down x 5#i32 5 rfl (by decide) (by decide)
  exact ⟨y,run,run',by rw [reg,is]; norm_num⟩

theorem units (x : Std.U32) : ∃ y, x >>> 10#i32 = ok y ∧ Std.U32.wrapping_shr x (IScalar.hcast .U32 10#i32) = y ∧
    (y &&& 4095#u32).val = bits x.val 10 12 := by
  obtain ⟨y,run,run',is⟩ := down x 10#i32 10 rfl (by decide) (by decide)
  refine ⟨y,run,run',?_⟩
  rw [UScalar.val_and,is,bits,Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 12

theorem mask (x c m : Std.U32) : x &&& m = c ↔ x.val &&& m.val = c.val := by
  rw [← UScalar.val_and]; exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩

theorem masked_bv {x : Std.U32} {m c : BitVec 32} (h : x.bv &&& m = c) : x.val &&& m.toNat = c.toNat := by
  rw [← h,BitVec.toNat_and]; rfl

/-! ### Distances -/

theorem wide (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = x.val := by
  have small : x.val < 2 ^ 64 := x.bv.isLt
  simp [core.convert.num.FromI128U64.from]
  rw [Int.bmod_eq_emod]
  split_ifs <;> omega

theorem apart (x y : Std.U64) : ∃ d : Std.I128,
    core.convert.num.FromI128U64.from x - core.convert.num.FromI128U64.from y = ok d ∧
      Std.I128.wrapping_sub (core.convert.num.FromI128U64.from x) (core.convert.num.FromI128U64.from y) = d ∧ d.val = (x.val : Int) - y.val := by
  have a : x.val < 2 ^ 64 := x.bv.isLt
  have b : y.val < 2 ^ 64 := y.bv.isLt
  obtain ⟨d,run,run',is⟩ := WideInts.minus _ _ (wide x) (wide y) (by omega)
  exact ⟨d,run,run',is⟩

theorem within (d : Std.I128) : within_reach d = ok (decide (-2^20 ≤ d.val ∧ d.val < 2^20)) := by
  have a : REACH = ok 1048576#i128 := by unfold REACH; rfl
  have b : Std.I128.wrapping_neg 1048576#i128 = (-1048576)#i128 := by decide
  have c : ¬ (1048576#i128 = (-170141183460469231731687303715884105728)#i128) := by decide
  simp only [within_reach,a,bind_ok,massert,c,not_false_eq_true,ite_true,lift,b,WideInts.window]
  rfl

theorem paged (x : Std.U64) : ((x &&& ~~~4095#u64).val : Int) = pageOf x.val := by
  have e : (x &&& ~~~4095#u64).bv = (x.bv >>> 12) <<< 12 := by
    change x.bv &&& ~~~4095#64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    replace hk : k < 64 := hk
    interval_cases k <;> simp
  change (((x &&& ~~~4095#u64).bv.toNat : Nat) : Int) = _
  rw [e]
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  change (((x.bv >>> 12 <<< 12 : BitVec 64).toNat : Nat) : Int) = pageOf (x.bv.toNat : Nat)
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pageOf]
  omega

/-! ### Reading `adrp` -/

private theorem field (w : Std.U32) : far w.val = (w.bv.extractLsb' 5 19 ++ w.bv.extractLsb' 29 2 : BitVec 21).toInt := by
  have : BitVec.ofNat 32 w.val = w.bv := BitVec.ofNat_toNat 32 w.bv |>.trans (BitVec.setWidth_eq _)
  rw [far,this]

private theorem signed_field (w : BitVec 32) :
    (((((w >>> 5 &&& 524287#32) <<< 2) ||| (w >>> 29 &&& 3#32)).setWidth 64) <<< 43).sshiftRight 43 =
      (w.extractLsb' 5 19 ++ w.extractLsb' 29 2 : BitVec 21).signExtend 64 := by
  bitwise [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w

private theorem signed (w : Std.U32) : ∃ r, bald_aarch64_encoding.adr_immediate w = ok r ∧ r.val = far w.val := by
  refine ⟨_,by straight [bald_aarch64_encoding.adr_immediate],?_⟩
  rw [field,← BitVec.toInt_signExtend_of_le (v := 64) (by omega)]
  exact congrArg BitVec.toInt (signed_field w.bv)

private theorem sum_shift (a b : BitVec 64) : (a + b <<< 12).toNat = (a.toNat + b.toNat*4096) % 2^64 := by
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; exact Nat.add_mod_mod _ _ _

private theorem rebuilt (x : Std.U64) (y : Std.I64) :
    (IScalar.hcast .U64 (core.num.I64.wrapping_add (UScalar.hcast .I64 x) ⟨y.bv <<< (12#i32).toNat⟩)).bv = (x.bv + y.bv <<< 12 : BitVec 64) := by
  rw [Straight.bvHcast]
  change BitVec.signExtend 64 (_ : BitVec 64) = _
  rw [BitVec.signExtend_eq]
  change (BitVec.setWidth 64 (x.bv : BitVec 64)) + _ = _
  rw [BitVec.setWidth_eq]
  rfl

theorem adrp_page_is (w : Std.U32) (pc : Std.U64) : ∃ r, adrp_page w pc = ok r ∧ ∀ p, r = some p →
    w.val &&& 0x9f000000 = 0x90000000 ∧ ∃ k : Int, (p.val : Int) = pageOf pc.val+4096*far w.val+2^64*k := by
  obtain ⟨n,run,is⟩ := signed w
  by_cases h : w &&& 2667577344#u32 = 2415919104#u32
  · refine ⟨_,by simp only [adrp_page,lift,bind_ok,h,bne_self_eq_false,Bool.false_eq_true,ite_false,run,
      Straight.sal n 12#i32 (by decide)]; rfl,?_⟩
    rintro p ⟨⟩
    refine ⟨(mask _ _ _).mp h,?_⟩
    have page : (((pc &&& ~~~4095#u64).bv.toNat : Nat) : Int) = pageOf pc.val := paged pc
    have b : n.val = (n.bv.toNat : Int) - (if n.val < 0 then 2^64 else 0) := by
      have : n.val = n.bv.toInt := rfl
      have lt : n.bv.toNat < 2^64 := n.bv.isLt
      rw [this,BitVec.toInt_eq_toNat_cond]
      change (if 2*n.bv.toNat < 2^64 then (n.bv.toNat : Int) else n.bv.toNat-((2^64 : Nat) : Int)) = _
      split_ifs <;> omega
    have c := sum_shift (pc &&& ~~~4095#u64).bv n.bv
    rw [← is,← page]
    refine ⟨-((((pc &&& ~~~4095#u64).bv.toNat + n.bv.toNat*4096) / 2^64 : Nat) : Int) + (if n.val < 0 then 4096 else 0),?_⟩
    refine (congrArg (fun b : BitVec 64 => (b.toNat : Int)) (rebuilt _ n)).trans ?_
    refine (congrArg (Nat.cast (R := Int)) c).trans ?_
    split_ifs at b ⊢ <;> omega
  · exact ⟨none,by simp only [adrp_page,lift,bind_ok,bne_iff_ne.mpr h,ite_true],by simp⟩

/-! ### Making `adr` and `adrp` -/

private theorem patch (base : Std.U32) (offset : Std.I64) :
    ∃ r, bald_aarch64_encoding.patch_adr base offset = ok r ∧
      (r.bv.extractLsb' 5 19 ++ r.bv.extractLsb' 29 2 : BitVec 21) = offset.bv.setWidth 21 ∧
      r.bv &&& 0x9f00001f#32 = base.bv &&& 0x9f00001f#32 := by
  refine ⟨_,by straight [bald_aarch64_encoding.patch_adr],?_,?_⟩
  · bitwise using base
  · bitwise using base

private theorem narrow (x : BitVec 128) (small : -2^20 ≤ x.toInt ∧ x.toInt < 2^20) :
    ((x.signExtend 64).setWidth 21).toInt = x.toInt := by
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide)]
  have lt := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at small ⊢
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  split_ifs at * <;> omega

private theorem less {a b m : Nat} (h : a &&& m = b &&& m) (n : Nat) (sub : m &&& n = n) : a &&& n = b &&& n := by
  rw [← sub,← Nat.and_assoc,h,Nat.and_assoc]

/-- An `adr` or `adrp` for a register, by its opcode. -/
theorem made (op r : Std.U32) (d : Std.I128) (kind : op = 0x10000000#u32 ∨ op = 0x90000000#u32) (small : r.val < 32)
    (near : -2^20 ≤ d.val ∧ d.val < 2^20) : ∃ w, bald_aarch64_encoding.patch_adr (op ||| r) (IScalar.cast .I64 d) = ok w ∧
      w.val &&& 0x9f000000 = op.val ∧ w.val%32 = r.val ∧ far w.val = d.val := by
  obtain ⟨w,run,is,kept⟩ := patch (op ||| r) (IScalar.cast .I64 d)
  have kept : w.val &&& 0x9f00001f = (op.val ||| r.val) &&& 0x9f00001f := by
    have := congrArg BitVec.toNat kept
    rw [BitVec.toNat_and,BitVec.toNat_and] at this
    rw [← UScalar.val_or]; exact this
  have top : w.val &&& 0x9f000000 = (op.val ||| r.val) &&& 0x9f000000 := less kept _ (by decide)
  have low : w.val &&& 31 = (op.val ||| r.val) &&& 31 := less kept _ (by decide)
  have low' : w.val % 32 = w.val &&& 31 := (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
  refine ⟨w,run,?_,?_,?_⟩
  · rw [top]
    generalize r.val = k at small ⊢
    rcases kind with rfl | rfl <;> interval_cases k <;> rfl
  · rw [low',low]
    generalize r.val = k at small ⊢
    rcases kind with rfl | rfl <;> interval_cases k <;> rfl
  · rw [field,is]
    exact narrow d.bv near

/-- `adr` -/
theorem encode_adr_is (pc target : Std.U64) (r : Std.U32) (small : r.val < 32) : ∃ o, encode_adr pc target r = ok o ∧
    ∀ w, o = some w → w.val &&& 0x9f000000 = 0x10000000 ∧ w.val%32 = r.val ∧ r.val ≠ 31 ∧ (pc.val : Int)+far w.val = target.val := by
  by_cases h : r = 31#u32
  · exact ⟨none,by simp only [encode_adr,h,ite_true],by simp⟩
  have h' : r.val ≠ 31 := fun e => h (UScalar.eq_of_val_eq e)
  obtain ⟨d,run,run',is⟩ := apart target pc
  by_cases near : -2^20 ≤ d.val ∧ d.val < 2^20
  · obtain ⟨w,put,top,low,aim⟩ := made 0x10000000#u32 r d (.inl rfl) small near
    refine ⟨some w,by simp only [encode_adr,h,ite_false,lift,bind_ok,run,run',within,near,and_self,decide_true,ite_true,put],?_⟩
    rintro _ ⟨⟩
    exact ⟨top,low,h',by omega⟩
  · exact ⟨none,by simp only [encode_adr,h,ite_false,lift,bind_ok,run,run',within,near,decide_false,Bool.false_eq_true],by simp⟩

private theorem pages (x y : Std.U64) : ∃ d p : Std.I128,
    core.convert.num.FromI128U64.from (x &&& ~~~4095#u64) - core.convert.num.FromI128U64.from (y &&& ~~~4095#u64) = ok d ∧
      Std.I128.wrapping_sub (core.convert.num.FromI128U64.from (x &&& ~~~4095#u64))
        (core.convert.num.FromI128U64.from (y &&& ~~~4095#u64)) = d ∧
      d >>> 12#i32 = ok p ∧ Std.I128.wrapping_shr d (IScalar.hcast .U32 12#i32) = p ∧ p.val = (pageOf x.val - pageOf y.val) / 4096 := by
  obtain ⟨d,run,run',is⟩ := apart (x &&& ~~~4095#u64) (y &&& ~~~4095#u64)
  rw [paged,paged] at is
  refine ⟨d,⟨d.bv.sshiftRight 12⟩,run,run',Straight.sar _ _ (by decide),
    (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg d.bv.sshiftRight (by decide)),?_⟩
  rw [← is]
  change (d.bv.sshiftRight 12).toInt = d.bv.toInt / 4096
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl

theorem opcode (w : Nat) : w &&& 0xffc00000 = w/2^22%2^10*2^22 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases h : i < 32
  · have table : ∀ i < 32, Nat.testBit 0xffc00000 i = decide (22 ≤ i) := by decide
    rw [table i h]
    by_cases k : 22 ≤ i
    · simp [k,show i-22 < 10 by omega,show 22+(i-22) = i by omega]
    · simp [k]
  · have : Nat.testBit 0xffc00000 i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : _ < 2^32) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this,show ¬ i-22 < 10 by omega]

/-- An instruction from its opcode, the offset that it has, and its registers. -/
private theorem join (op r k : Nat) (small : r < 32) (fits : k < 4096) (kind : op%2^22 = 0) :
    let w := op ||| k*1024 ||| r*32 ||| r
    w &&& 0xffc00000 = op &&& 0xffc00000 ∧ w%32 = r ∧ w/32%32 = r ∧ bits w 10 12 = k := by
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero kind
  have a : 2^22*q ||| k*1024 = 2^22*q+k*1024 := (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  have b : 2^22*q+k*1024 ||| r*32 = 2^22*q+k*1024+r*32 := by
    rw [show 2^22*q+k*1024 = 2^10*(2^12*q+k) by ring]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  have c : 2^22*q+k*1024+r*32 ||| r = 2^22*q+k*1024+r*32+r := by
    rw [show 2^22*q+k*1024+r*32 = 2^5*(2^17*q+32*k+r) by ring]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  simp only [a,b,c,opcode,bits,Nat.shiftRight_eq_div_pow]
  clear a b c kind
  norm_num
  have a : (4194304*q+k*1024+r*32+r)/4194304 = q := by omega
  have b : (4194304*q+k*1024+r*32+r)/32 = 131072*q+32*k+r := by omega
  have c : (4194304*q+k*1024+r*32+r)/1024 = 4096*q+k := by omega
  rw [a,b,c]
  refine ⟨rfl,?_,?_,?_⟩ <;> omega

private theorem up (x : Std.U32) (s : Std.I32) (n : Nat) (is : s.toNat = n) (lo : 0 ≤ s.val) (small : n < 32) (fits : x.val*2^n < 2^32) :
    ∃ y, x <<< s = ok y ∧ Std.U32.wrapping_shl x (IScalar.hcast .U32 s) = y ∧ y.val = x.val*2^n := by
  refine ⟨_,Straight.shl x s ⟨lo,by change _ < 32; omega⟩,Straight.shlU32 x s ⟨lo,by omega⟩,?_⟩
  change (x.bv <<< s.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,is]
  exact Nat.mod_eq_of_lt fits

/-- `adrp; add` -/
theorem encode_adrp_add_is (pc target : Std.U64) (r : Std.U32) (small : r.val < 32) : ∃ o, encode_adrp_add pc target r = ok o ∧
    ∀ v w, o = some (v,w) → v.val &&& 0x9f000000 = 0x90000000 ∧ v.val%32 = r.val ∧ r.val ≠ 31 ∧ w.val &&& 0xffc00000 = 0x91000000 ∧
      w.val%32 = r.val ∧ w.val/32%32 = r.val ∧ pageOf pc.val+4096*far v.val+bits w.val 10 12 = target.val := by
  by_cases h : r = 31#u32
  · exact ⟨none,by simp only [encode_adrp_add,h,ite_true],by simp⟩
  have h' : r.val ≠ 31 := fun e => h (UScalar.eq_of_val_eq e)
  obtain ⟨d,p,run,run',shift,shift',is⟩ := pages target pc
  by_cases near : -2^20 ≤ p.val ∧ p.val < 2^20
  · obtain ⟨v,put,top,low,aim⟩ := made 0x90000000#u32 r p (.inr rfl) small near
    have cut : (UScalar.cast .U32 target &&& 4095#u32).val = target.val % 4096 := by
      rw [UScalar.val_and]
      have : (UScalar.cast .U32 target).val = target.val % 2^32 := by simp [UScalar.cast_val_eq]
      rw [this]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 12).trans (Nat.mod_mod_of_dvd _ (by decide))
    obtain ⟨a,first,first',a_is⟩ := up (UScalar.cast .U32 target &&& 4095#u32) 10#i32 10 rfl (by decide) (by decide) (by omega)
    obtain ⟨b,second,second',b_is⟩ := up r 5#i32 5 rfl (by decide) (by decide) (by omega)
    refine ⟨some (v,2432696320#u32 ||| a ||| b ||| r),?_,?_⟩
    · simp only [encode_adrp_add,h,ite_false,lift,bind_ok,run,run',shift,shift',within,near,and_self,decide_true,ite_true,put,first,first',second,second']
    rintro _ _ ⟨⟩
    have j := join 0x91000000 r.val (target.val%4096) small (Nat.mod_lt _ (by decide)) (by decide)
    simp only [UScalar.val_or,a_is,b_is,cut]
    refine ⟨top,low,h',j.1,j.2.1,j.2.2.1,?_⟩
    have := j.2.2.2
    rw [show (2432696320#u32 : Std.U32).val = 0x91000000 from rfl]
    erw [this]
    rw [aim,is,pageOf,pageOf]
    push_cast
    omega
  · refine ⟨none,?_,by simp⟩
    simp only [encode_adrp_add,h,ite_false,lift,bind_ok,run,run',shift,shift',within,near,decide_false,Bool.false_eq_true]

/-! ### Reading groups -/

theorem branch_some {α} (x : α) : core.option.Try.branch (some x) = ok (.Continue x) := rfl
theorem branch_none {α} : core.option.Try.branch (none : Option α) = ok (.Break none) := rfl
theorem leave_none {α} : core.option.FromResidual.from_residual α none = ok none := rfl

theorem plus (x y : Std.U64) : ∀ z, U64.checked_add x y = some z → z.val = x.val+y.val := fun z h => by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact this.2.1

/-- What `adrp; add` leaves in a register. Rust counts modulo 2^64. -/
theorem adrp_add_target_is (v w : Std.U32) (pc : Std.U64) : ∃ o, adrp_add_target v pc w = ok o ∧ ∀ r t, o = some (r,t) →
    v.val &&& 0x9f000000 = 0x90000000 ∧ v.val%32 ≠ 31 ∧ r.val = v.val%32 ∧ w.val &&& 0xffc00000 = 0x91000000 ∧ w.val/32%32 = v.val%32 ∧
      w.val%32 = v.val%32 ∧ ∃ k : Int, (t.val : Int) = pageOf pc.val+4096*far v.val+bits w.val 10 12+2^64*k := by
  obtain ⟨b,shift,wrap,b_is⟩ := from_ w
  obtain ⟨u,shift',wrap',u_is⟩ := units w
  obtain ⟨o,page,o_is⟩ := adrp_page_is v pc
  unfold adrp_add_target
  simp only [lift,bind_ok,shift,shift',wrap,wrap',page,bne_iff_ne,ne_eq,ite_not]
  split_ifs with h1 h2 h3 h4
  · exact ⟨none,rfl,by simp⟩
  · cases o with
    | none => exact ⟨none,by simp only [branch_none,bind_ok,leave_none],by simp⟩
    | some p =>
      obtain ⟨kind,k,is⟩ := o_is p rfl
      rw [branch_some]
      simp only [bind_ok]
      cases sum : U64.checked_add p (UScalar.cast .U64 (u &&& 4095#u32)) with
      | none => exact ⟨none,by simp only [branch_none,bind_ok,leave_none],by simp⟩
      | some t =>
        refine ⟨_,by simp only [branch_some,bind_ok]; rfl,?_⟩
        rintro _ _ ⟨⟩
        have a := plus _ _ _ sum
        have b : (UScalar.cast .U64 (u &&& 4095#u32)).val = bits w.val 10 12 := by
          rw [← u_is]; exact UScalar.cast_val_mod_pow_greater_numBits_eq .U64 _ (by decide)
        refine ⟨kind,fun e => h2 (UScalar.eq_of_val_eq (by rw [reg,e]; rfl)),reg v,(mask _ _ _).mp h1,?_,?_,k,?_⟩
        · rw [← b_is,h3,reg]
        · rw [← reg,h4,reg]
        · rw [a,b]; push_cast; rw [is]; ring
  all_goals exact ⟨none,rfl,by simp⟩

/-- The slot of a load from the GOT. -/
theorem got_slot_is (v w : Std.U32) (pc : Std.U64) : ∃ o, got_slot v pc w = ok o ∧ ∀ r t, o = some (r,t) →
    v.val &&& 0x9f000000 = 0x90000000 ∧ v.val%32 ≠ 31 ∧ r.val = v.val%32 ∧ w.val &&& 0xffc00000 = 0xf9400000 ∧ w.val/32%32 = v.val%32 ∧
      w.val%32 = v.val%32 ∧ ∃ k : Int, (t.val : Int) = pageOf pc.val+4096*far v.val+8*bits w.val 10 12+2^64*k := by
  obtain ⟨b,shift,wrap,b_is⟩ := from_ w
  obtain ⟨u,shift',wrap',u_is⟩ := units w
  obtain ⟨o,page,o_is⟩ := adrp_page_is v pc
  have b : (UScalar.cast .U64 (u &&& 4095#u32)).val = bits w.val 10 12 := by
    rw [← u_is]; exact UScalar.cast_val_mod_pow_greater_numBits_eq .U64 _ (by decide)
  have fits : bits w.val 10 12 < 4096 := Nat.mod_lt _ (by decide)
  obtain ⟨m,times,times',m_is⟩ : ∃ m, UScalar.cast .U64 (u &&& 4095#u32) <<< 3#i32 = ok m ∧
      Std.U64.wrapping_shl (UScalar.cast .U64 (u &&& 4095#u32)) (IScalar.hcast .U32 3#i32) = m ∧ m.val = 8*bits w.val 10 12 := by
    refine ⟨_,Straight.shl _ 3#i32 (by decide),Straight.shlU64 _ 3#i32 (by decide),?_⟩
    refine (BitVec.toNat_shiftLeft).trans ?_
    rw [Nat.shiftLeft_eq]
    change (UScalar.cast .U64 (u &&& 4095#u32)).val*8 % 2^64 = _
    rw [b]; omega
  unfold got_slot
  simp only [lift,bind_ok,shift,shift',wrap,wrap',page,bne_iff_ne,ne_eq,ite_not,times,times']
  split_ifs with h1 h2 h3 h4
  · exact ⟨none,rfl,by simp⟩
  · cases o with
    | none => exact ⟨none,by simp only [branch_none,bind_ok,leave_none],by simp⟩
    | some p =>
      obtain ⟨kind,k,is⟩ := o_is p rfl
      rw [branch_some]
      simp only [bind_ok]
      cases sum : U64.checked_add p m with
      | none => exact ⟨none,by simp only [branch_none,bind_ok,leave_none],by simp⟩
      | some t =>
        refine ⟨_,by simp only [branch_some,bind_ok]; rfl,?_⟩
        rintro _ _ ⟨⟩
        refine ⟨kind,fun e => h2 (UScalar.eq_of_val_eq (by rw [reg,e]; rfl)),reg v,(mask _ _ _).mp h1,?_,?_,k,?_⟩
        · rw [← b_is,h4,reg]
        · rw [← reg,h3,reg]
        · rw [plus _ _ _ sum,m_is]; push_cast; rw [is]; ring
  all_goals exact ⟨none,rfl,by simp⟩

/-- The second `adrp` repeats the first. -/
theorem same_page_is (v w : Std.U32) (a b : Std.U64) (low : a.val < 2^62 ∧ b.val < 2^62) : ∃ o, same_page v a w b = ok o ∧ (o = true →
    v.val &&& 0x9f000000 = 0x90000000 ∧ w.val &&& 0x9f000000 = 0x90000000 ∧ v.val%32 = w.val%32 ∧
      pageOf a.val+4096*far v.val = pageOf b.val+4096*far w.val) := by
  obtain ⟨o,page,o_is⟩ := adrp_page_is v a
  obtain ⟨o',page',o_is'⟩ := adrp_page_is w b
  unfold same_page
  simp only [lift,bind_ok,page,page',bne_iff_ne,ne_eq,ite_not]
  split_ifs with h1 h2
  · exact ⟨false,rfl,by simp⟩
  · cases o with
    | none => exact ⟨false,rfl,by simp⟩
    | some p =>
      cases o' with
      | none => exact ⟨false,rfl,by simp⟩
      | some q =>
        refine ⟨_,rfl,fun e => ?_⟩
        obtain ⟨kind,k,is⟩ := o_is p rfl
        obtain ⟨kind',k',is'⟩ := o_is' q rfl
        have e : p = q := by simpa using e
        subst e
        have far_ : ∀ x : Nat, -2^20 ≤ far x ∧ far x < 2^20 := fun x => ⟨BitVec.le_toInt _,BitVec.toInt_lt⟩
        have := far_ v.val; have := far_ w.val
        refine ⟨kind,kind',by rw [← reg,h2,reg],?_⟩
        simp only [pageOf] at *
        omega
  · exact ⟨false,rfl,by simp⟩

/-! ### Accesses -/

open MachoLink.Reloc (scale) in
theorem scale_opcode (w : Std.U32) : scale (BitVec.ofNat 32 w.val) = scale (BitVec.ofNat 32 (w.val &&& 0xffc00000)) := by
  have cut : BitVec.ofNat 32 (w.val &&& 0xffc00000) = BitVec.ofNat 32 w.val &&& 0xffc00000#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.and_mod_two_pow]
  rw [cut]
  generalize BitVec.ofNat 32 w.val = x
  have a : x &&& 0xffc00000#32 &&& (0x1fc00000 : BitVec 32) = x &&& (0x1fc00000 : BitVec 32) := by rw [BitVec.and_assoc]; rfl
  have b : x &&& 0xffc00000#32 &&& (0x3b000000 : BitVec 32) = x &&& (0x3b000000 : BitVec 32) := by rw [BitVec.and_assoc]; rfl
  have c : x &&& 0xffc00000#32 &&& (0x04800000 : BitVec 32) = x &&& (0x04800000 : BitVec 32) := by rw [BitVec.and_assoc]; rfl
  have d : (x &&& 0xffc00000#32) >>> 30 = x >>> 30 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  simp only [scale,a,b,c,d]

/-- What a load has to be to become relative to its own address. -/
theorem literal_form_is (m : Std.U32) : ∃ o, literal_form m = ok o ∧ ∀ s op, o = some (s,op) →
    MachoLink.Reloc.scale (BitVec.ofNat 32 m.val) = some s.val ∧ op.val%2^24 = 0 ∧ op.val < 2^32 ∧ s.val < 4 ∧ op.val &&& 0x3b000000 = 0x18000000 ∧
      MachoLink.Meaning.literal op.val = some (m.val &&& 0xffc00000) ∧ m.val &&& 0xffc00000 &&& 0x3b000000 = 0x39000000 ∧
      (m.val &&& 0xffc00000 &&& 0x00400000 ≠ 0 ∨ m.val &&& 0xffc00000 &&& 0x04800000 = 0x00800000) := by
  rw [scale_opcode]
  have e : (m &&& 4290772992#u32).val = m.val &&& 0xffc00000 := UScalar.val_and ..
  unfold literal_form
  simp only [lift,bind_ok]
  rw [← e]
  split
  all_goals first
    | (rename_i h; refine ⟨_,rfl,?_⟩; rintro _ _ ⟨⟩; rw [h]; decide)
    | exact ⟨none,rfl,by simp⟩

theorem scaled_access_is (m : Std.U32) : ∃ o, scaled_access m = ok o ∧ ∀ s load, o = some (s,load) →
    MachoLink.Reloc.scale (BitVec.ofNat 32 m.val) = some s.val ∧ s.val < 5 ∧ m.val &&& 0xffc00000 &&& 0x3b000000 = 0x39000000 ∧
      (load = true → m.val &&& 0xffc00000 &&& 0x00400000 ≠ 0 ∨ m.val &&& 0xffc00000 &&& 0x04800000 = 0x00800000) := by
  rw [scale_opcode]
  have e : (m &&& 4290772992#u32).val = m.val &&& 0xffc00000 := UScalar.val_and ..
  unfold scaled_access
  simp only [lift,bind_ok]
  rw [← e]
  split
  all_goals first
    | (rename_i h; refine ⟨_,rfl,?_⟩; rintro _ _ ⟨⟩; rw [h]; decide)
    | exact ⟨none,rfl,by simp⟩

private theorem fourth (d : Std.I128) : d &&& 3#i128 = 0#i128 ↔ d.val%4 = 0 := by
  have a : (d &&& 3#i128).bv.toNat = d.bv.toNat%4 := by
    change (d.bv &&& 3#128).toNat = _
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have b : d.val%4 = ((d.bv.toNat%4 : Nat) : Int) := by
    change d.bv.toInt%4 = _
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  rw [IScalar.eq_equiv_bv_eq,b]
  constructor
  · intro h; rw [← a,h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [a]; exact_mod_cast h

private theorem quarter (d : Std.I128) : ∃ q, d >>> 2#i32 = ok q ∧
    Std.I128.wrapping_shr d (IScalar.hcast .U32 2#i32) = q ∧
    ((IScalar.hcast .U32 q &&& 524287#u32).val : Int) = d.val/4%2^19 := by
  refine ⟨_,Straight.sar d 2#i32 (by decide),(IScalar.eq_equiv_bv_eq _ _).mpr (congrArg d.bv.sshiftRight (by decide)),?_⟩
  rw [UScalar.val_and]
  refine (congrArg (Nat.cast (R := Int)) (Nat.and_two_pow_sub_one_eq_mod _ 19)).trans ?_
  have a : (d.bv.sshiftRight 2).toInt = d.val/4 := by
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
  change (((((d.bv.sshiftRight 2).signExtend 32).toNat%2^19 : Nat)) : Int) = _
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),BitVec.toNat_setWidth,← a]
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem opcode8 (w : Nat) : w &&& 0xff000000 = w/2^24%2^8*2^24 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases h : i < 32
  · have table : ∀ i < 32, Nat.testBit 0xff000000 i = decide (24 ≤ i) := by decide
    rw [table i h]
    by_cases k : 24 ≤ i
    · simp [k,show i-24 < 8 by omega,show 24+(i-24) = i by omega]
    · simp [k]
  · have : Nat.testBit 0xff000000 i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : _ < 2^32) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this,show ¬ i-24 < 8 by omega]

private theorem join8 (op r k : Nat) (small : r < 32) (fits : k < 2^19) (kind : op%2^24 = 0) (whole : op < 2^32) :
    let w := op ||| k*32 ||| r
    w &&& 0xff000000 = op ∧ w%32 = r ∧ bits w 5 19 = k := by
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero kind
  have a : 2^24*q ||| k*32 = 2^24*q+k*32 := (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  have b : 2^24*q+k*32 ||| r = 2^24*q+k*32+r := by
    rw [show 2^24*q+k*32 = 2^5*(2^19*q+k) by ring]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  simp only [a,b,opcode8,bits,Nat.shiftRight_eq_div_pow]
  clear a b kind
  norm_num at *
  have a : (16777216*q+k*32+r)/16777216 = q := by omega
  have b : (16777216*q+k*32+r)/32 = 524288*q+k := by omega
  rw [a,b]
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem scaled (m s : Std.U32) (small : s.val < 5) (u : Std.U32) (u_is : (u &&& 4095#u32).val = bits m.val 10 12) :
    ∃ y, UScalar.cast .U64 (u &&& 4095#u32) <<< s = ok y ∧
      Std.U64.wrapping_shl (UScalar.cast .U64 (u &&& 4095#u32)) s = y ∧ y.val = 2^s.val*bits m.val 10 12 := by
  have b : (UScalar.cast .U64 (u &&& 4095#u32)).val = bits m.val 10 12 := by
    rw [← u_is]; exact UScalar.cast_val_mod_pow_greater_numBits_eq .U64 _ (by decide)
  have fits : bits m.val 10 12 < 4096 := Nat.mod_lt _ (by decide)
  refine ⟨_,Straight.shlBy _ s (by change s.val < 64; omega),Straight.shlU64By _ s (by omega),?_⟩
  refine (BitVec.toNat_shiftLeft).trans ?_
  rw [Nat.shiftLeft_eq]
  change (UScalar.cast .U64 (u &&& 4095#u32)).val*2^s.val % 2^64 = _
  rw [b,Nat.mul_comm]
  generalize s.val = k at *
  exact Nat.mod_eq_of_lt (by interval_cases k <;> omega)

/-- A load relative to its own address does the work of the one with an offset. -/
theorem literal_load_is (m : Std.U32) (pc base : Std.U64) : ∃ o, literal_load m pc base = ok o ∧ ∀ l, o = some l →
    MachoLink.Meaning.Stands pc.val m.val l.val base.val := by
  obtain ⟨f,form,f_is⟩ := literal_form_is m
  unfold literal_load
  rw [form]
  cases f with
  | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
  | some f =>
  obtain ⟨s,op⟩ := f
  obtain ⟨size,round,whole,small,kind,lit,old,load⟩ := f_is s op rfl
  obtain ⟨u,shift,wrap,u_is⟩ := units m
  obtain ⟨y,times,times',y_is⟩ := scaled m s (by omega) u u_is
  simp only [bind_ok,branch_some]
  change ∃ o, Std.bind _ _ = ok o ∧ _
  simp only [lift,bind_ok,shift,wrap,times,times']
  cases sum : U64.checked_add base y with
  | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
  | some t =>
  obtain ⟨d,run,run',d_is⟩ := apart t pc
  simp only [bind_ok,branch_some,run,run',bne_iff_ne,ne_eq,ite_not,within]
  by_cases four : d &&& 3#i128 = 0#i128
  case neg => exact ⟨none,by simp only [four,ite_false],by simp⟩
  by_cases near : -2^20 ≤ d.val ∧ d.val < 2^20
  case neg => exact ⟨none,by simp only [four,near,ite_true,decide_false,Bool.false_eq_true,ite_false],by simp⟩
  obtain ⟨q,cut,cut',q_is⟩ := quarter d
  obtain ⟨z,put,put',z_is⟩ := up (IScalar.hcast .U32 q &&& 524287#u32) 5#i32 5 rfl (by decide) (by decide) (by omega)
  refine ⟨some (op ||| z ||| (m &&& 31#u32)),?_,?_⟩
  · simp only [four,near,and_self,ite_true,decide_true,cut,cut',bind_ok,put,put']
  rintro _ ⟨⟩
  have j := join8 op.val (m.val%32) (IScalar.hcast .U32 q &&& 524287#u32).val (Nat.mod_lt _ (by decide)) (by omega) round whole
  simp only at j
  have is : (op ||| z ||| (m &&& 31#u32)).val = op.val ||| (IScalar.hcast .U32 q &&& 524287#u32).val*32 ||| m.val%32 := by
    rw [UScalar.val_or,UScalar.val_or,z_is,reg]; norm_num
  rw [is]
  generalize (op.val ||| (IScalar.hcast .U32 q &&& 524287#u32).val*32 ||| m.val%32) = l at *
  refine ⟨?_,?_,load,?_,j.2.1,s.val,size,?_⟩
  · rw [MachoLink.Meaning.masked j.1 0x3b000000 (by decide),kind]
  · rw [← lit,MachoLink.Meaning.literal,MachoLink.Meaning.literal,j.1]
    refine congrArg (fun k => List.lookup k _) (?_ : op.val = op.val &&& 0xff000000)
    conv_lhs => rw [← j.1]
    conv_rhs => rw [← j.1,Nat.and_assoc,Nat.and_self]
  · rw [← old,Nat.and_assoc]; rfl
  · rw [j.2.2]
    have := (fourth d).mp four
    have p := plus _ _ _ sum
    rw [y_is] at p
    rw [MachoLink.extend]
    generalize (IScalar.hcast .U32 q &&& 524287#u32).val = v at *
    have e : ((2^s.val*bits m.val 10 12 : Nat) : Int) = t.val-base.val := by omega
    push_cast at e
    rw [e]
    split_ifs <;> omega

private theorem swap (m k : Nat) (whole : m < 2^32) (fits : k < 4096) :
    let l := (m &&& 0xffc003ff) ||| k*1024
    l &&& 0xffc00000 = m &&& 0xffc00000 ∧ l%32 = m%32 ∧ l/32%32 = m/32%32 ∧ bits l 10 12 = k := by
  have a : m &&& 0xffc003ff = m/2^22*2^22 ||| m%2^10 := by
    rw [show 0xffc003ff = 0xffc00000 ||| (2^10-1) from rfl,Nat.and_or_distrib_left,Nat.and_two_pow_sub_one_eq_mod,opcode,
      Nat.mod_eq_of_lt (by omega : m/2^22 < 2^10)]
  have b : m/2^22*2^22 ||| k*1024 = 2^22*(m/2^22)+k*1024 := by
    rw [Nat.mul_comm (m/2^22)]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  have c : 2^22*(m/2^22)+k*1024 ||| m%2^10 = 2^22*(m/2^22)+k*1024+m%2^10 := by
    rw [show 2^22*(m/2^22)+k*1024 = 2^10*(2^12*(m/2^22)+k) by ring]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  simp only [a,Nat.or_right_comm _ (m%2^10),b,c,opcode,bits,Nat.shiftRight_eq_div_pow]
  clear a b c
  norm_num
  have a : (4194304*(m/4194304)+k*1024+m%1024)/4194304 = m/4194304 := by omega
  have b : (4194304*(m/4194304)+k*1024+m%1024)/1024 = 4096*(m/4194304)+k := by omega
  rw [a,b]
  refine ⟨rfl,?_,?_,?_⟩ <;> omega

private theorem shrU64By (x : Std.U64) (s : Std.U32) (h : s.val < 64) : Std.U64.wrapping_shr x s = ⟨x.bv >>> s.val⟩ := by
  refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight ?_)
  exact Nat.mod_eq_of_lt h

theorem with_offset_is (m s : Std.U32) (n : Std.U64) (small : s.val < 5) (low : n.val < 2^20) : ∃ o, with_offset m s n = ok o ∧
    ∀ l, o = some l → l.val &&& 0xffc00000 = m.val &&& 0xffc00000 ∧ l.val%32 = m.val%32 ∧ l.val/32%32 = m.val/32%32 ∧
      2^s.val*bits l.val 10 12 = n.val := by
  obtain ⟨u,down,down',u_is⟩ : ∃ u, n >>> s = ok u ∧ Std.U64.wrapping_shr n s = u ∧ u.val = n.val/2^s.val := by
    refine ⟨_,Straight.shrBy n s (by change s.val < 64; omega),shrU64By n s (by omega),?_⟩
    exact (BitVec.toNat_ushiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)
  have le : u.val*2^s.val ≤ n.val := by rw [u_is]; exact Nat.div_mul_le_self _ _
  obtain ⟨b,back,back',b_is⟩ : ∃ b, u <<< s = ok b ∧ Std.U64.wrapping_shl u s = b ∧ b.val = u.val*2^s.val := by
    refine ⟨_,Straight.shlBy u s (by change s.val < 64; omega),Straight.shlU64By u s (by omega),?_⟩
    refine (BitVec.toNat_shiftLeft).trans ?_
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt le (lt_trans low (by decide)))
  have c : (4095#u32 : Std.U32) <<< 10#i32 = ok 4193280#u32 := rfl
  unfold with_offset
  have c' : Std.U32.wrapping_shl 4095#u32 (IScalar.hcast .U32 10#i32) = 4193280#u32 := by decide
  simp only [down,down',back,back',c',bind_ok,bne_iff_ne,ne_eq,ite_not,c,lift]
  by_cases same : b = n
  case neg => exact ⟨none,by simp only [same,ite_false],by simp⟩
  by_cases big : u > 4095#u64
  case pos => exact ⟨none,by simp only [same,big,ite_true],by simp⟩
  have fits : u.val < 4096 := by have : ¬ 4095 < u.val := big; omega
  have cast : (UScalar.cast .U32 u).val = u.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
  obtain ⟨z,put,put',z_is⟩ := up (UScalar.cast .U32 u) 10#i32 10 rfl (by decide) (by decide) (by omega)
  refine ⟨some (m &&& ~~~4193280#u32 ||| z),by simp only [same,big,ite_true,ite_false,put,put',bind_ok],?_⟩
  rintro _ ⟨⟩
  have is : (m &&& ~~~4193280#u32 ||| z).val = (m.val &&& 0xffc003ff) ||| u.val*1024 := by
    rw [UScalar.val_or,UScalar.val_and,z_is,cast]; rfl
  rw [is]
  obtain ⟨a,b',c,d⟩ := swap m.val u.val m.bv.isLt fits
  refine ⟨a,b',c,?_⟩
  rw [d,Nat.mul_comm,← b_is,same]

theorem moves_base_is (m : Std.U32) : ∃ o, moves_base m = ok o ∧ (o = false → m.val &&& 0x04000000 ≠ 0 ∨ m.val%32 ≠ m.val/32%32) := by
  obtain ⟨b,shift,wrap,b_is⟩ := from_ m
  have c : (1#u32 : Std.U32) <<< 26#i32 = ok 67108864#u32 := rfl
  unfold moves_base
  have c' : Std.U32.wrapping_shl 1#u32 (IScalar.hcast .U32 26#i32) = 67108864#u32 := by decide
  simp only [c,c',lift,bind_ok,shift,wrap]
  split_ifs with h
  · refine ⟨_,rfl,fun e => .inr fun same => ?_⟩
    have : m &&& 31#u32 = b &&& 31#u32 := UScalar.eq_of_val_eq (by rw [reg,b_is,same])
    simp [this] at e
  · exact ⟨false,rfl,fun _ => .inl fun e => h ((mask _ _ _).mpr e)⟩

/-- `l` is the access `m` with `more` added to its offset. If it stores the register of its address, nothing was added. -/
structure Folds (m l more : Nat) : Prop where
  old : m &&& 0xffc00000 &&& 0x3b000000 = 0x39000000
  code : l &&& 0xffc00000 = m &&& 0xffc00000
  register : l%32 = m%32
  base : l/32%32 = m/32%32
  offset : ∃ k, MachoLink.Reloc.scale (BitVec.ofNat 32 m) = some k ∧ 2^k*bits l 10 12 = more+2^k*bits m 10 12
  safe : (m &&& 0xffc00000 &&& 0x00400000 ≠ 0 ∨ m &&& 0xffc00000 &&& 0x04800000 = 0x00800000) ∨
    m &&& 0x04000000 ≠ 0 ∨ m%32 ≠ m/32%32 ∨ more = 0

/-- An access that takes over what `add` added. -/
theorem fold_is (m : Std.U32) (target : Std.U64) (load : Bool) : ∃ o, fold_pageoff_into_memory m target load = ok o ∧
    ∀ l, o = some l → Folds m.val l.val (target.val%4096) := by
  obtain ⟨f,form,f_is⟩ := scaled_access_is m
  unfold fold_pageoff_into_memory
  rw [form]
  cases f with
  | none => exact ⟨none,by simp only [bind_ok,branch_none,leave_none],by simp⟩
  | some f =>
  obtain ⟨s,does⟩ := f
  obtain ⟨size,small,old,loads⟩ := f_is s does rfl
  obtain ⟨u,shift,wrap,u_is⟩ := units m
  obtain ⟨y,times,times',y_is⟩ := scaled m s small u u_is
  have low : (target &&& 4095#u64).val = target.val%4096 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  have fits : bits m.val 10 12 < 4096 := Nat.mod_lt _ (by decide)
  have y_lt : y.val < 2^17 := by
    rw [y_is]; generalize s.val = k at *; interval_cases k <;> omega
  have room : (target &&& 4095#u64).val+y.val ≤ Std.U64.max := by
    rw [low]; have : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
    omega
  obtain ⟨t,sum,sum',t_is⟩ := Straight.plus64 (target &&& 4095#u64) y room
  obtain ⟨o,made_,o_is⟩ := with_offset_is m s t small (by rw [t_is,low]; omega)
  obtain ⟨moves,moves_run,moves_is⟩ := moves_base_is m
  have same : core.convert.num.FromU64U32.from (u &&& 4095#u32) = UScalar.cast .U64 (u &&& 4095#u32) := rfl
  simp only [bind_ok,branch_some]
  change ∃ o, (if (does != load) = true then _ else _) = ok o ∧ _
  simp only [lift,bind_ok,shift,wrap,same,times,times',sum,sum',made_,moves_run,bne_iff_ne,ne_eq,ite_not]
  by_cases kind : does = load
  case neg => exact ⟨none,by simp only [kind,ite_false],by simp⟩
  subst kind
  have done_ : ∀ l, o = some l → _ → Folds m.val l.val (target.val%4096) := fun l h safe =>
    have ⟨a,b,c,d⟩ := o_is l h
    ⟨old,a,b,c,⟨s.val,size,by rw [d,t_is,low,y_is]⟩,safe⟩
  cases does with
  | true => exact ⟨o,by simp only [ite_true],fun l h => done_ l h (.inl (loads rfl))⟩
  | false =>
    by_cases zero : target &&& 4095#u64 = 0#u64
    · exact ⟨o,by simp only [zero,ite_true,Bool.false_eq_true,ite_false],
        fun l h => done_ l h (.inr (.inr (.inr (by rw [← low,zero]; rfl))))⟩
    · cases moves with
      | true => exact ⟨none,by simp only [zero,ite_true,Bool.false_eq_true,ite_false],by simp⟩
      | false =>
        exact ⟨o,by simp only [zero,Bool.false_eq_true,ite_false,ite_true],
          fun l h => done_ l h ((moves_is rfl).elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))⟩

#print axioms same_page_is
#print axioms encode_adr_is
#print axioms literal_load_is
#print axioms with_offset_is
#print axioms fold_is
end MachoHintWords
