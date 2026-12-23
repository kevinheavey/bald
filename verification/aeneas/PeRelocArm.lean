import PeRelocWord

/-! What each ARM64 instruction field of a relocation holds afterwards, in
terms of the reference's `Field.write`. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field PeField PeRelocWord
open PeLink.Reloc (low extend bits insert scale)
namespace PeRelocArm
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem patch_add (file : Slice Std.U8) (p : Std.Usize) (offset : Std.U64) :
    ∃ r after, arm64.patch_add file p offset = ok (r,after) ∧ Edited file after p.val 4 r fun w =>
      some (insert w 10 12 ((offset.val + bits w 10 12) % 4096)) := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    obtain ⟨x,imm,v⟩ := imm12_word (core.num.U32.from_le_bytes a) offset 0#u32 (by decide)
    refine ⟨_,_,by follow [arm64.patch_add,run,imm],stored room rfl ((put _).is ?_)⟩
    rw [LeFields.value32,v,Stub.word32,value]
    congr 1
    change (offset.val % 4096 / 1 + _) % 4096 = _
    omega
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [arm64.patch_add,run],refused (fun h => absurd h room) (keep _)⟩

theorem patch_high (file : Slice Std.U8) (p : Std.Usize) (offset : Std.U64) :
    ∃ r after, arm64.patch_high file p offset = ok (r,after) ∧ Edited file after p.val 4 r fun w =>
      let v := (offset.val + bits w 10 12) / 4096
      if v < 4096 then some (insert w 10 12 v) else none := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    obtain ⟨b,p1,p1',v1⟩ := right32I (core.num.U32.from_le_bytes a) 10#i32 (by decide)
    have m := mask32 b 4095#u32 12 (by decide)
    have imm : (core.convert.num.FromU64U32.from (b &&& 4095#u32)).val = bits (word file.val p.val 4) 10 12 := by
      have : (core.convert.num.FromU64U32.from (b &&& 4095#u32)).val = (b &&& 4095#u32).val := by simp
      rw [this,m,v1,Stub.word32,value]; rfl
    have total : (core.num.U64.saturating_add offset (core.convert.num.FromU64U32.from (b &&& 4095#u32))).val =
        min (2 ^ 64 - 1) (offset.val + bits (word file.val p.val 4) 10 12) := by
      rw [← imm]
      change (BitVec.ofNat 64 (min (UScalar.max .U64) _)).toNat = _
      have top : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max,U64.max,U64.numBits]
      rw [BitVec.toNat_ofNat,top,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨c,p2,p2',v2⟩ := right64I _ 12#i32 (by decide)
    rw [total] at v2
    change c.val = _ / 4096 at v2
    by_cases big : c > 4095#u64
    · have big' : 4095 < c.val := big
      exact ⟨_,_,by follow [arm64.patch_high,run,p1,p1',p2,p2',big],
        refused (fun _ => ite_eq_right (by omega)) same⟩
    · have small : ¬4095 < c.val := big
      have cut : (UScalar.cast .U32 c).val = c.val := by
        change (c.bv.setWidth 32).toNat = c.bv.toNat
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by change c.val < _; omega)
      obtain ⟨r,p5,v5⟩ := patch_field (core.num.U32.from_le_bytes a) (UScalar.cast .U32 c) 10#u32 12#u32 (.inl ⟨rfl,rfl⟩)
      refine ⟨_,_,by follow [arm64.patch_high,run,p1,p1',p2,p2',big,p5],
        stored room (ite_eq_left (by omega)) ((put _).is ?_)⟩
      rw [LeFields.value32,v5,cut,Stub.word32,value,v2]
      change insert _ 10 12 _ = _
      congr 1
      omega
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [arm64.patch_high,run],refused (fun h => absurd h room) (keep _)⟩

theorem patch_access (file : Slice Std.U8) (p : Std.Usize) (offset : Std.U64) :
    ∃ r after, arm64.patch_access file p offset = ok (r,after) ∧ Edited file after p.val 4 r fun w =>
      if offset.val % 2 ^ scale w = 0 then
        some (insert w 10 12 ((offset.val % 4096 / 2 ^ scale w + bits w 10 12) % 2 ^ (12 - scale w))) else none := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    obtain ⟨b,s,p1,p1',p2,p2',vs,small⟩ := access_scale (core.num.U32.from_le_bytes a)
    rw [Stub.word32,value] at vs
    obtain ⟨c,p3,p3',v3⟩ := power s (by omega)
    obtain ⟨d,p4,p4',v4⟩ := Straight.minus64 c 1#u64 (by rw [v3]; exact Nat.one_le_two_pow)
    have m := mask64 offset d s.val (by rw [v4,v3]; rfl)
    have split : ∀ (c : Prop) [Decidable c], (if c then (ok 4#u32 : Result Std.U32) else ok 0#u32) =
        ok (if c then 4#u32 else 0#u32) := fun c _ => by split <;> rfl
    have test : (offset &&& d != 0#u64) = !decide (offset.val % 2 ^ scale (word file.val p.val 4) = 0) := by
      rw [← vs,← m]
      by_cases z : offset &&& d = 0#u64
      · simp [z]
      · have : (offset &&& d).val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
        rw [decide_eq_false this]; exact bne_iff_ne.mpr z
    by_cases aligned : offset.val % 2 ^ scale (word file.val p.val 4) = 0
    · obtain ⟨r,p5,v5⟩ := imm12_word (core.num.U32.from_le_bytes a) offset s small
      simp only [aligned,decide_true,Bool.not_true] at test
      refine ⟨_,_,by follow [arm64.patch_access,run,p1,p1',split,p2,p2',p3,p3',p4,p4',test,Bool.false_eq_true,p5],
        stored room (ite_eq_left aligned) ((put _).is ?_)⟩
      rw [LeFields.value32,v5,Stub.word32,value,vs]
    · simp only [aligned,decide_false,Bool.not_false] at test
      exact ⟨_,_,by follow [arm64.patch_access,run,p1,p1',split,p2,p2',p3,p3',p4,p4',test],
        refused (fun _ => ite_eq_right aligned) same⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [arm64.patch_access,run],refused (fun h => absurd h room) (keep _)⟩

private theorem reach (v : Std.I128) :
    arm64.fits_adr v = ok (decide (-2 ^ 20 ≤ v.val ∧ v.val < 2 ^ 20)) := by
  straight [arm64.fits_adr,window]

/-- Units from the place to the target, and the target. -/
private theorem address (w : Std.U32) (target site : Std.I128) (s : Std.U32) (small : s.val < 128)
    (t : -2 ^ 64 ≤ target.val ∧ target.val < 2 ^ 64) (p : -2 ^ 65 ≤ site.val ∧ site.val < 2 ^ 65) :
    ∃ u x, arm64.address w target site s = ok (u,x) ∧
      x.val = target.val + extend 21 (bits w.val 5 19 * 4 + bits w.val 29 2) ∧
      u.val = x.val / ((2 ^ s.val : Nat) : Int) - site.val / ((2 ^ s.val : Nat) : Int) ∧
      -2 ^ 66 ≤ x.val ∧ x.val < 2 ^ 66 := by
  obtain ⟨i,run,vi⟩ := adr_immediate w
  have bound : -2 ^ 20 ≤ i.val ∧ i.val < 2 ^ 20 := by
    rw [vi,extend]
    have : bits w.val 5 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have : bits w.val 29 2 < 2 ^ 2 := Nat.mod_lt _ (by decide)
    split <;> omega
  have wi : (core.convert.num.FromI128I64.from i).val = i.val := by simp
  obtain ⟨x,p1,p1',v1⟩ := plus target _ rfl wi (by omega)
  obtain ⟨y,p2,p2',v2⟩ := floor x s small
  obtain ⟨z,p3,p3',v3⟩ := floor site s small
  have pos : (0 : Int) < ((2 ^ s.val : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have near : ∀ a : Int, -2 ^ 66 ≤ a ∧ a < 2 ^ 66 → -2 ^ 66 ≤ a / ((2 ^ s.val : Nat) : Int) ∧ a / ((2 ^ s.val : Nat) : Int) < 2 ^ 66 := by
    intro a ⟨lo,hi⟩
    constructor
    · rw [Int.le_ediv_iff_mul_le pos]; nlinarith
    · rw [Int.ediv_lt_iff_lt_mul pos]; nlinarith
  have := near x.val (by omega)
  have := near site.val (by omega)
  obtain ⟨u,p4,p4',v4⟩ := minus _ _ v2 v3 (by omega)
  exact ⟨u,x,by follow [arm64.address,run,p1,p1',p2,p2',p3,p3',p4,p4'],by rw [v1,vi],v4,by omega,by omega⟩

private theorem cut64 (v : Std.I128) (h : -2 ^ 20 ≤ v.val ∧ v.val < 2 ^ 20) : (IScalar.cast .I64 v).val = v.val := by
  change (v.bv.signExtend 64).toInt = v.bv.toInt
  have h' : -2 ^ 20 ≤ v.bv.toInt ∧ v.bv.toInt < 2 ^ 20 := h
  rw [BitVec.toInt_signExtend,Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]

/-- The word with `v` in its ADR immediate, as `Field.write .adr` puts it. -/
def adr (w : Nat) (v : Int) : Nat := insert (insert w 5 19 (low 21 v / 4)) 29 2 (low 21 v % 4)

/-- Units of `2^s` bytes from a place to the target that `w` names. -/
def units (s : Nat) (target site : Int) (w : Nat) : Int :=
  (target + extend 21 (bits w 5 19 * 4 + bits w 29 2)) / ((2 ^ s : Nat) : Int) - site / ((2 ^ s : Nat) : Int)

theorem patch_address (file : Slice Std.U8) (p : Std.Usize) (target site : Std.U64) (s : Std.U32) (small : s.val < 128) :
    ∃ r after, arm64.patch_address file p target site s = ok (r,after) ∧ Edited file after p.val 4 r fun w =>
      let v := units s.val target.val site.val w
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v) else none := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    obtain ⟨vt,_,_⟩ := nat64 target
    obtain ⟨vs,_,_⟩ := nat64 site
    obtain ⟨u,x,find,vx,vu,_,_⟩ := address (core.num.U32.from_le_bytes a) (core.convert.num.FromI128U64.from target)
      (core.convert.num.FromI128U64.from site) s small (by omega) (by omega)
    rw [vx,vt,vs,Stub.word32,value] at vu
    change u.val = units s.val target.val site.val (word file.val p.val 4) at vu
    by_cases fits : -2 ^ 20 ≤ u.val ∧ u.val < 2 ^ 20
    · obtain ⟨r,patch,vr⟩ := patch_adr (core.num.U32.from_le_bytes a) (IScalar.cast .I64 u)
      refine ⟨_,_,by follow [arm64.patch_address,run,find,reach,fits,and_self,decide_true,patch],
        stored room (ite_eq_left (vu ▸ fits)) ((put _).is ?_)⟩
      rw [LeFields.value32,vr,cut64 u fits,Stub.word32,value,vu]; rfl
    · exact ⟨_,_,by follow [arm64.patch_address,run,find,reach,fits,decide_false,Bool.false_eq_true],
        refused (fun _ => ite_eq_right (vu ▸ fits)) same⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [arm64.patch_address,run],refused (fun h => absurd h room) (keep _)⟩

private theorem doubled (x : Std.I128) (s : Std.U32) (small : s.val < 64)
    (h : -2 ^ 100 ≤ x.val * ((2 ^ s.val : Nat) : Int) ∧ x.val * ((2 ^ s.val : Nat) : Int) < 2 ^ 100) :
    ∃ z, x <<< s = ok z ∧ Std.I128.wrapping_shl x s = z ∧ z.val = x.val * ((2 ^ s.val : Nat) : Int) := by
  refine ⟨_,Straight.salBy x s (by change _ < 128; omega),
    (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt (by change _ < 128; omega))),?_⟩
  change (x.bv <<< s.val).toInt = _
  rw [BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod,Int.shiftLeft_eq]
  change Int.bmod (x.val * ((2 ^ s.val : Nat) : Int)) _ = _
  exact Int.bmod_eq_of_le (by change -(2 ^ 128 / 2 : Int) ≤ _; omega) (by change _ < ((2 ^ 128 + 1) / 2 : Int); omega)

/-- `movz` as Rust assembles it. -/
private theorem movz_word (w v : Std.U32) (h : v.val < 65536) :
    ∃ y, v <<< 5#i32 = ok y ∧ Std.U32.wrapping_shl v (IScalar.hcast .U32 5#i32) = y ∧
      ((3531603968#u32 ||| y) ||| (w &&& 31#u32)).val = PeLink.Reloc.movz w.val v.val := by
  refine ⟨_,Straight.shl v 5#i32 (by decide),Straight.shlU32 v 5#i32 (by decide),?_⟩
  change ((3531603968#32 ||| v.bv <<< 5) ||| (w.bv &&& 31#32)).toNat = 0xd2800000 + v.bv.toNat * 32 + w.bv.toNat % 32
  have h' : v.bv.toNat < 65536 := h
  have high : v.bv = (v.bv.extractLsb' 0 16).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat]
    simp only [Nat.shiftRight_zero]; omega
  trans (0x694#11 ++ (v.bv.extractLsb' 0 16 ++ w.bv.extractLsb' 0 5) : BitVec 32).toNat
  · apply congrArg BitVec.toNat
    rw [high]
    refine BitVec.eq_of_getLsbD_eq fun k (hk : k < 32) => ?_
    simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
    interval_cases k <;> simp
  · rw [BitVec.toNat_append,BitVec.toNat_append,Nat.shiftLeft_eq,Nat.shiftLeft_eq,BitVec.extractLsb'_toNat,
      BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftRight_zero,Nat.mod_eq_of_lt h',
      Nat.mul_comm v.bv.toNat,← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),Nat.mul_comm (BitVec.toNat _),
      ← Nat.two_pow_add_eq_or_of_lt (by have := Nat.mod_lt w.bv.toNat (show 0 < 2 ^ 5 by decide); omega)]
    change 2 ^ 21 * 0x694 + _ = _
    omega

/-- The value that MOVZ loads if ADR or ADRP is out of reach. -/
def whole (s : Nat) (target : Int) (w : Nat) : Int :=
  (target + extend 21 (bits w 5 19 * 4 + bits w 29 2)) / ((2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int)

private theorem within (v : Std.I128) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdI128 core.cmp.PartialOrdI128 core.cmp.PartialOrdI128
      ⟨0#i128,65535#i128,false⟩ v = ok (decide (0 ≤ v.val ∧ v.val < 65536)) := by
  have a : (0#i128 : Std.I128).val = 0 := rfl
  have b : (65535#i128 : Std.I128).val = 65535 := rfl
  by_cases h : 0 ≤ v.val
  · have e : (v.val ≤ 65535) = (v.val < 65536) := propext (by omega)
    simp [core.ops.range.RangeInclusive.contains,core.cmp.impls.PartialOrdI128.le,h,a,b,e]
  · simp [core.ops.range.RangeInclusive.contains,core.cmp.impls.PartialOrdI128.le,h,a]

theorem patch_constant (file : Slice Std.U8) (p : Std.Usize) (target site : Std.U64) (s : Std.U32) (small : s.val < 64) :
    ∃ r after, arm64.patch_constant file p target site s = ok (r,after) ∧ Edited file after p.val 4 r fun w =>
      let v := units s.val (extend 64 target.val) site.val w
      let c := whole s.val (extend 64 target.val) w
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v)
      else if 0 ≤ c ∧ c < 65536 then some (PeLink.Reloc.movz w c.toNat) else none := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    obtain ⟨vt,_,_⟩ := int64 target
    obtain ⟨vs,_,_⟩ := nat64 site
    obtain ⟨u,x,find,vx,vu,lo,hi⟩ := address (core.num.U32.from_le_bytes a)
      (core.convert.num.FromI128I64.from (UScalar.hcast .I64 target))
      (core.convert.num.FromI128U64.from site) s (by omega) (by omega) (by omega)
    rw [vt,Stub.word32,value] at vx
    rw [vx,vs] at vu
    change u.val = units s.val (extend 64 target.val) site.val (word file.val p.val 4) at vu
    by_cases fits : -2 ^ 20 ≤ u.val ∧ u.val < 2 ^ 20
    · obtain ⟨r,patch,vr⟩ := patch_adr (core.num.U32.from_le_bytes a) (IScalar.cast .I64 u)
      refine ⟨_,_,by follow [arm64.patch_constant,run,find,reach,fits,and_self,decide_true,patch],
        stored room (ite_eq_left (vu ▸ fits)) ((put _).is ?_)⟩
      rw [LeFields.value32,vr,cut64 u fits,Stub.word32,value,vu]; rfl
    · have pos : (0 : Int) < ((2 ^ s.val : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
      obtain ⟨y,p1,p1',v1⟩ := floor x s (by omega)
      have down := Int.ediv_mul_le x.val (Int.ne_of_gt pos)
      have up := Int.lt_ediv_add_one_mul_self x.val pos
      have size : ((2 ^ s.val : Nat) : Int) ≤ 2 ^ 63 := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : s.val ≤ 63)
      have near : x.val - 2 ^ 63 < x.val / ((2 ^ s.val : Nat) : Int) * ((2 ^ s.val : Nat) : Int) := by
        rw [Int.add_mul] at up; omega
      obtain ⟨z,p2,p2',v2⟩ := doubled y s small (by rw [v1]; omega)
      have is : z.val = whole s.val (extend 64 target.val) (word file.val p.val 4) := by rw [v2,v1,vx]; rfl
      by_cases room' : 0 ≤ z.val ∧ z.val < 65536
      · have cut : (IScalar.hcast .U32 z).val = z.val.toNat := by
          rw [cut32,low,Int.emod_eq_of_lt room'.1 (by change _ < (2 ^ 32 : Int); omega)]
        obtain ⟨m,p3,p3',v3⟩ := movz_word (core.num.U32.from_le_bytes a) (IScalar.hcast .U32 z) (by rw [cut]; omega)
        refine ⟨_,_,by follow [arm64.patch_constant,run,find,reach,fits,decide_false,Bool.false_eq_true,p1,p1',p2,p2',
            core.ops.range.RangeInclusive.new,within,room',and_self,decide_true,p3,p3'],
          stored room ((ite_eq_right (vu ▸ fits)).trans (ite_eq_left (is ▸ room'))) ((put _).is ?_)⟩
        rw [LeFields.value32,v3,cut,Stub.word32,value,is]
      · exact ⟨_,_,by follow [arm64.patch_constant,run,find,reach,fits,decide_false,Bool.false_eq_true,p1,p1',p2,p2',
            core.ops.range.RangeInclusive.new,within,room'],
          refused (fun _ => (ite_eq_right (vu ▸ fits)).trans (ite_eq_right (is ▸ room'))) same⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [arm64.patch_constant,run],refused (fun h => absurd h room) (keep _)⟩

private theorem sarI32By (x : Std.I32) (s : Std.U32) (h : s.val < 32) :
    x >>> s = ok ⟨x.bv.sshiftRight s.val⟩ ∧ Std.I32.wrapping_shr x s = ⟨x.bv.sshiftRight s.val⟩ := by
  constructor
  · change IScalar.shiftRight x s.val = _
    simp only [IScalar.shiftRight,show s.val < IScalarTy.I32.numBits from h,ite_true]
  · exact (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.sshiftRight (Nat.mod_eq_of_lt h))

private theorem quadruple (x : BitVec 32) (v : Int) (e : x.toInt = v) (h : -2 ^ 28 ≤ v ∧ v < 2 ^ 28) :
    (x.signExtend 64 <<< 2).toInt = 4 * v := by
  rw [BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod,Int.shiftLeft_eq,BitVec.toInt_signExtend_of_le (by decide),e,
    Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
  omega

/-- The addend in a branch, in bytes. -/
theorem branch_addend (w b : Std.U32) {l n : Nat} (shape : Branch b.val l n) :
    ∃ r, arm64.branch_addend w b = ok r ∧ r.val = 4 * extend n (bits w.val l n) := by
  have bound : ∀ n, n ≤ 26 → -2 ^ 28 ≤ extend n (bits w.val l n) ∧ extend n (bits w.val l n) < 2 ^ 28 := by
    intro n hn
    have a : bits w.val l n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
    have b : 2 ^ n ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hn
    rw [extend]; split <;> omega
  have none : ∀ (e : BitVec 32) (n : Nat), e.toNat = bits w.val l n → e = 0#32 → 4 * extend n (bits w.val l n) = 0 := by
    intro e n is zero
    rw [← is,zero]; simp [extend]
  rcases shape with ⟨hb,rfl,rfl⟩ | ⟨hb,rfl,rfl⟩ | ⟨hb,rfl,rfl⟩ <;>
    (rw [literal b _ (by decide) hb]
     simp (disch := decide) only [arm64.branch_addend,lift,bind_ok,Straight.sub,Straight.shr,Straight.shrU32,
       Straight.shlBy,shlU32By,sarI32By,Straight.sal,Straight.shlI64,ite_eq_left,ite_eq_right])
  · change ∃ r, (if (⟨w.bv >>> 0 &&& 67108863#32⟩ : Std.U32) = 0#u32 then ok 0#i64 else
      ok ⟨((((w.bv >>> 0 &&& 67108863#32) <<< 6).setWidth 32).sshiftRight 6).signExtend 64 <<< 2⟩) = ok r ∧ _
    have cut : (w.bv >>> 0 &&& 67108863#32).toNat = bits w.val 0 26 := by
      rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 26
    split
    · rename_i zero
      exact ⟨_,rfl,(none _ 26 cut (congrArg UScalar.bv zero)).symm⟩
    · refine ⟨_,rfl,quadruple _ _ ?_ (bound 26 (by decide))⟩
      have same : (((w.bv >>> 0 &&& 67108863#32) <<< 6).setWidth 32).sshiftRight 6 = (w.bv.extractLsb' 0 26).signExtend 32 := by
        bitwise [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w
      rw [same,BitVec.toInt_signExtend_of_le (by decide),extend_int,piece]; rfl
  · change ∃ r, (if (⟨w.bv >>> 5 &&& 524287#32⟩ : Std.U32) = 0#u32 then ok 0#i64 else
      ok ⟨((((w.bv >>> 5 &&& 524287#32) <<< 13).setWidth 32).sshiftRight 13).signExtend 64 <<< 2⟩) = ok r ∧ _
    have cut : (w.bv >>> 5 &&& 524287#32).toNat = bits w.val 5 19 := by
      rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 19
    split
    · rename_i zero
      exact ⟨_,rfl,(none _ 19 cut (congrArg UScalar.bv zero)).symm⟩
    · refine ⟨_,rfl,quadruple _ _ ?_ (bound 19 (by decide))⟩
      have same : (((w.bv >>> 5 &&& 524287#32) <<< 13).setWidth 32).sshiftRight 13 = (w.bv.extractLsb' 5 19).signExtend 32 := by
        bitwise [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w
      rw [same,BitVec.toInt_signExtend_of_le (by decide),extend_int,piece]; rfl
  · change ∃ r, (if (⟨w.bv >>> 5 &&& 16383#32⟩ : Std.U32) = 0#u32 then ok 0#i64 else
      ok ⟨((((w.bv >>> 5 &&& 16383#32) <<< 18).setWidth 32).sshiftRight 18).signExtend 64 <<< 2⟩) = ok r ∧ _
    have cut : (w.bv >>> 5 &&& 16383#32).toNat = bits w.val 5 14 := by
      rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 14
    split
    · rename_i zero
      exact ⟨_,rfl,(none _ 14 cut (congrArg UScalar.bv zero)).symm⟩
    · refine ⟨_,rfl,quadruple _ _ ?_ (bound 14 (by decide))⟩
      have same : (((w.bv >>> 5 &&& 16383#32) <<< 18).setWidth 32).sshiftRight 18 = (w.bv.extractLsb' 5 14).signExtend 32 := by
        bitwise [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w
      rw [same,BitVec.toInt_signExtend_of_le (by decide),extend_int,piece]; rfl

private theorem limit (v x : Std.I64) (k : Nat) (is : x.val = (2 ^ k : Nat)) :
    (-. x >>= fun y => core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      core.cmp.PartialOrdI64 {start := y, «end» := x} v) = ok (decide (-(2 ^ k : Nat) ≤ v.val ∧ v.val < (2 ^ k : Nat))) ∧
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      core.cmp.PartialOrdI64 {start := Std.I64.wrapping_neg x, «end» := x} v =
        ok (decide (-(2 ^ k : Nat) ≤ v.val ∧ v.val < (2 ^ k : Nat))) := by
  obtain ⟨y,p,p',vy⟩ := negate x (by rw [is]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _))
  replace p' : Std.I64.wrapping_neg x = y := p'
  constructor <;> simp only [p,p',bind_ok,bind_tc_ok,window64,vy,is]

-- One of the two alternatives serves each overflow mode.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem branch_fits (v : Std.I64) (b : Std.U32) {l n : Nat} (shape : Branch b.val l n) :
    fits_signed v b = ok (decide (-(2 ^ (n + 1) : Nat) ≤ v.val ∧ v.val < (2 ^ (n + 1) : Nat))) := by
  rcases shape with ⟨hb,rfl,rfl⟩ | ⟨hb,rfl,rfl⟩ | ⟨hb,rfl,rfl⟩ <;>
    (rw [literal b _ (by decide) hb]
     simp (disch := decide) only [fits_signed,lift,bind_ok,Straight.sub,Straight.salBy,Straight.shlI64By]
     first
       | (refine (limit v _ _ ?_).1; decide)
       | (refine (limit v _ _ ?_).2; decide))

/-- The signed 64-bit distance from the place to the target and addend. -/
def distance (target site : Nat) (addend : Int) : Int := Int.bmod (target + addend - site) (2 ^ 64)

theorem cut_insert (w l : Nat) {n : Nat} (v : Int) (h : n ≤ 32) : insert w l n (low 32 v) = insert w l n (low n v) := by
  have e : low 32 v % 2 ^ n = low n v % 2 ^ n := by
    apply Int.natCast_inj.mp
    have p : ∀ k, (0 : Int) < ((2 ^ k : Nat) : Int) := fun k => Int.natCast_pos.mpr (Nat.two_pow_pos _)
    rw [low,low,Int.natCast_emod,Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (p _))),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (p _))),Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr
        (Nat.pow_dvd_pow 2 h)),Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  rw [PeLink.Reloc.insert,PeLink.Reloc.insert,e]

/-- A test of the two low bits of a signed number. -/
theorem remainder (d : Std.I64) : (d &&& 3#i64 != 0#i64) = !decide (d.val % 4 = 0) := by
  have e : (d &&& 3#i64 = 0#i64) ↔ d.val % 4 = 0 := by
    rw [IScalar.eq_equiv_bv_eq]
    change d.bv &&& 3#64 = 0#64 ↔ d.bv.toInt % 4 = 0
    rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toInt_eq_toNat_cond]
    rw [show (3#64).toNat = 2 ^ 2 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    change _ = 0 ↔ _
    split <;> omega
  by_cases z : d.val % 4 = 0
  · rw [e.mpr z,decide_eq_true z]; rfl
  · rw [decide_eq_false z]; exact bne_iff_ne.mpr (fun h => z (e.mp h))

theorem quarter (d : Std.I64) : d >>> 2#i32 = ok ⟨d.bv.sshiftRight 2⟩ ∧
    Std.I64.wrapping_shr d (IScalar.hcast .U32 2#i32) = ⟨d.bv.sshiftRight 2⟩ ∧ (⟨d.bv.sshiftRight 2⟩ : Std.I64).val = d.val / 4 := by
  refine ⟨Straight.sar d 2#i32 (by decide),rfl,?_⟩
  change (d.bv.sshiftRight 2).toInt = _
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl

theorem patch_branch (file : Slice Std.U8) (p : Std.Usize) (target site : Std.U64) (b : Std.U32) {l n : Nat}
    (shape : Branch b.val l n) :
    ∃ r after, arm64.patch_branch file p target site b = ok (r,after) ∧ Edited file after p.val 4 r fun w =>
      let v := distance target.val site.val (4 * extend n (bits w l n))
      if v % 4 = 0 ∧ -(2 ^ (n + 1) : Nat) ≤ v ∧ v < (2 ^ (n + 1) : Nat) then some (insert w l n (low n (v / 4))) else none := by
  by_cases room : p.val + 4 ≤ file.val.length
  · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file p room
    obtain ⟨i,find,vi⟩ := branch_addend (core.num.U32.from_le_bytes a) b shape
    rw [Stub.word32,value] at vi
    obtain ⟨d,delta⟩ : ∃ d : Std.I64,
      UScalar.hcast .I64 (core.num.U64.wrapping_sub (U64.wrapping_add_signed target i) site) = d := ⟨_,rfl⟩
    have vd : d.val = distance target.val site.val (4 * extend n (bits (word file.val p.val 4) l n)) := by
      rw [← delta]
      change (((U64.wrapping_add_signed target i).bv - site.bv).setWidth 64).toInt = _
      rw [BitVec.setWidth_eq]
      have e : (U64.wrapping_add_signed target i).bv = target.bv + i.bv := by
        exact (UScalar.wrapping_add_signed_bv_eq target i).trans (congrArg _ (BitVec.signExtend_eq _))
      rw [e,BitVec.toInt_sub,BitVec.toInt_add,BitVec.toInt_eq_toNat_bmod (x := target.bv),
        BitVec.toInt_eq_toNat_bmod (x := site.bv),distance,← vi]
      simp only [Int.bmod_add_bmod,Int.bmod_sub_bmod,Int.sub_bmod_bmod]
      rfl
    have test := remainder d
    by_cases aligned : d.val % 4 = 0
    · by_cases fits : -(2 ^ (n + 1) : Nat) ≤ d.val ∧ d.val < (2 ^ (n + 1) : Nat)
      · have shift := quarter d
        obtain ⟨width,p1,p1',v1⟩ := Straight.minus32 b 2#u32 (by rcases shape with h | h | h <;> (change 2 ≤ b.val; omega))
        change width.val = b.val - 2 at v1
        obtain ⟨lsb,p2,v2⟩ : ∃ lsb, (if b = 28#u32 then (ok 0#u32 : Result Std.U32) else ok 5#u32) = ok lsb ∧ lsb.val = l := by
          rcases shape with ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ <;> rw [literal b _ (by decide) h]
          exacts [⟨0#u32,rfl,rfl⟩,⟨5#u32,rfl,rfl⟩,⟨5#u32,rfl,rfl⟩]
        obtain ⟨r,patch,vr⟩ := patch_field (core.num.U32.from_le_bytes a) (IScalar.hcast .U32 (⟨d.bv.sshiftRight 2⟩ : Std.I64)) lsb width (by
            rcases shape with ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩
            exacts [.inr (.inl ⟨v2,by omega⟩),.inr (.inr (.inl ⟨v2,by omega⟩)),.inr (.inr (.inr ⟨v2,by omega⟩))])
        simp only [aligned,decide_true,Bool.not_true] at test
        refine ⟨_,_,by follow [arm64.patch_branch,run,find,delta,test,Bool.false_eq_true,branch_fits d b shape,fits,and_self,
            decide_true,p1,p1',p2,shift.1,shift.2.1,patch],
          stored room (ite_eq_left (vd ▸ ⟨aligned,fits⟩)) ((put _).is ?_)⟩
        have vn : width.val = n := by rcases shape with ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ <;> omega
        rw [LeFields.value32,vr,v2,vn,cut32',Stub.word32,value,shift.2.2,vd]
        have small : n ≤ 32 := by rcases shape with ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ <;> decide
        exact cut_insert _ _ _ small
      · simp only [aligned,decide_true,Bool.not_true] at test
        exact ⟨_,_,by follow [arm64.patch_branch,run,find,delta,test,Bool.false_eq_true,branch_fits d b shape,fits,decide_false],
          refused (fun _ => ite_eq_right (fun h => fits (vd ▸ h.2))) same⟩
    · simp only [aligned,decide_false,Bool.not_false] at test
      exact ⟨_,_,by follow [arm64.patch_branch,run,find,delta,test],
        refused (fun _ => ite_eq_right (fun h => aligned (vd ▸ h.1))) same⟩
  · obtain ⟨back,run,keep⟩ := outside 4#usize file p room
    exact ⟨_,_,by follow [arm64.patch_branch,run],refused (fun h => absurd h room) (keep _)⟩

#print axioms branch_addend
#print axioms branch_fits
#print axioms patch_access
#print axioms patch_constant
#print axioms patch_high

end PeRelocArm
