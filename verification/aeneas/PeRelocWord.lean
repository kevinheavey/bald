import PeField

/-! The instruction fields of ARM64, as the reference reads and writes them. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field PeField
open PeLink.Reloc (low extend bits insert)
namespace PeRelocWord
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem cat {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append,Nat.shiftLeft_eq,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt y.isLt]

theorem piece (w : BitVec 32) (l n : Nat) : (w.extractLsb' l n).toNat = bits w.toNat l n := by
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]; rfl

theorem shlU32By (x : Std.U32) (s : Std.U32) (h : s.val < 32) :
    Std.U32.wrapping_shl x s = ⟨x.bv <<< s.val⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt h))

theorem literal (x : Std.U32) (k : Nat) (h : k < 2 ^ 32) (e : x.val = k) : x = ⟨BitVec.ofNat 32 k⟩ :=
  UScalar.eq_of_val_eq (by rw [e]; change k = (BitVec.ofNat 32 k).toNat; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h])

/-- `patch_field` for the fields that relocations use. -/
theorem patch_field (w v : Std.U32) (l n : Std.U32)
    (shape : (l.val = 10 ∧ n.val = 12) ∨ (l.val = 0 ∧ n.val = 26) ∨ (l.val = 5 ∧ n.val = 19) ∨ (l.val = 5 ∧ n.val = 14)) :
    ∃ r, bald_aarch64_encoding.patch_field w l n v = ok r ∧ r.val = insert w.val l.val n.val v.val := by
  have small : w.bv.toNat < 2 ^ 32 := w.bv.isLt
  rcases shape with ⟨hl,hn⟩ | ⟨hl,hn⟩ | ⟨hl,hn⟩ | ⟨hl,hn⟩ <;>
    (rw [literal l _ (by decide) hl,literal n _ (by decide) hn]
     refine ⟨_,by
      simp (disch := decide) only [bald_aarch64_encoding.patch_field,lift,bind_ok,Straight.holds,Straight.sub,
        Straight.shlBy,Straight.shlU64By,shlU32By]
      rfl,?_⟩)
  · trans (w.bv.extractLsb' 22 10 ++ (v.bv.extractLsb' 0 12 ++ w.bv.extractLsb' 0 10) : BitVec 32).toNat
    · apply congrArg BitVec.toNat
      change w.bv &&& ~~~(0xfff#32 <<< 10) ||| (v.bv &&& 0xfff#32) <<< 10 = _
      bitwise using w
    · simp only [cat,piece]
      change _ = insert w.bv.toNat 10 12 v.bv.toNat
      simp only [bits,PeLink.Reloc.insert]; omega
  · trans (w.bv.extractLsb' 26 6 ++ v.bv.extractLsb' 0 26 : BitVec 32).toNat
    · apply congrArg BitVec.toNat
      change w.bv &&& ~~~(0x3ffffff#32 <<< 0) ||| (v.bv &&& 0x3ffffff#32) <<< 0 = _
      bitwise using w
    · simp only [cat,piece]
      change _ = insert w.bv.toNat 0 26 v.bv.toNat
      simp only [bits,PeLink.Reloc.insert]; omega
  · trans (w.bv.extractLsb' 24 8 ++ (v.bv.extractLsb' 0 19 ++ w.bv.extractLsb' 0 5) : BitVec 32).toNat
    · apply congrArg BitVec.toNat
      change w.bv &&& ~~~(0x7ffff#32 <<< 5) ||| (v.bv &&& 0x7ffff#32) <<< 5 = _
      bitwise using w
    · simp only [cat,piece]
      change _ = insert w.bv.toNat 5 19 v.bv.toNat
      simp only [bits,PeLink.Reloc.insert]; omega
  · trans (w.bv.extractLsb' 19 13 ++ (v.bv.extractLsb' 0 14 ++ w.bv.extractLsb' 0 5) : BitVec 32).toNat
    · apply congrArg BitVec.toNat
      change w.bv &&& ~~~(0x3fff#32 <<< 5) ||| (v.bv &&& 0x3fff#32) <<< 5 = _
      bitwise using w
    · simp only [cat,piece]
      change _ = insert w.bv.toNat 5 14 v.bv.toNat
      simp only [bits,PeLink.Reloc.insert]; omega

theorem adr_immediate (w : Std.U32) :
    ∃ r, bald_aarch64_encoding.adr_immediate w = ok r ∧ r.val = extend 21 (bits w.val 5 19 * 4 + bits w.val 29 2) := by
  refine ⟨_,by straight [bald_aarch64_encoding.adr_immediate],?_⟩
  have same : (((((w.bv >>> 5 &&& 524287#32) <<< 2) ||| (w.bv >>> 29 &&& 3#32)).setWidth 64) <<< 43).sshiftRight 43 =
      (w.bv.extractLsb' 5 19 ++ w.bv.extractLsb' 29 2 : BitVec 21).signExtend 64 := by
    bitwise [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w
  refine (congrArg BitVec.toInt same).trans ?_
  rw [BitVec.toInt_signExtend_of_le (by omega),extend_int,cat,piece,piece]
  rfl

theorem patch_adr (w : Std.U32) (v : Std.I64) : ∃ r, bald_aarch64_encoding.patch_adr w v = ok r ∧
    r.val = insert (insert w.val 5 19 (low 21 v.val / 4)) 29 2 (low 21 v.val % 4) := by
  have small : w.bv.toNat < 2 ^ 32 := w.bv.isLt
  refine ⟨_,by straight [bald_aarch64_encoding.patch_adr],?_⟩
  have cut : low 21 v.val = (v.bv.setWidth 21).toNat := by
    change low 21 v.bv.toInt = _
    rw [← low_cut v.bv (by decide),BitVec.signExtend_eq_setWidth_of_le _ (by decide)]
  trans (w.bv.extractLsb' 31 1 ++ ((v.bv.setWidth 21).extractLsb' 0 2 ++ (w.bv.extractLsb' 24 5 ++
    ((v.bv.setWidth 21).extractLsb' 2 19 ++ w.bv.extractLsb' 0 5))) : BitVec 32).toNat
  · apply congrArg BitVec.toNat
    refine BitVec.eq_of_getLsbD_eq fun k (hk : k < 32) => ?_
    simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
    interval_cases k <;> simp [BitVec.getElem_signExtend]
  · have p : ∀ l n, ((v.bv.setWidth 21).extractLsb' l n).toNat = bits (v.bv.setWidth 21).toNat l n := fun l n => by
      rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]; rfl
    have lt := (v.bv.setWidth 21).isLt
    simp only [cat,piece,p,cut]
    change _ = insert (insert w.bv.toNat 5 19 _) 29 2 _
    generalize (v.bv.setWidth 21).toNat = u at *
    simp only [bits,PeLink.Reloc.insert]; omega

/-! Shifts and masks as division and remainder -/

theorem right64 (x : Std.U64) (s : Std.U32) (h : s.val < 64) :
    ∃ z, x >>> s = ok z ∧ Std.U64.wrapping_shr x s = z ∧ z.val = x.val / 2 ^ s.val := by
  refine ⟨_,Straight.shrBy x s h,(UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt h)),?_⟩
  change (x.bv >>> s.val).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem right32 (x : Std.U32) (s : Std.U32) (h : s.val < 32) :
    ∃ z, x >>> s = ok z ∧ Std.U32.wrapping_shr x s = z ∧ z.val = x.val / 2 ^ s.val := by
  refine ⟨_,Straight.shrBy x s h,Straight.shrU32By x s h,?_⟩
  change (x.bv >>> s.val).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem right32I (x : Std.U32) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 32) :
    ∃ z, x >>> s = ok z ∧ Std.U32.wrapping_shr x (IScalar.hcast .U32 s) = z ∧ z.val = x.val / 2 ^ s.toNat := by
  refine ⟨_,Straight.shr x s h,Straight.shrU32 x s h,?_⟩
  change (x.bv >>> s.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem right64I (x : Std.U64) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 64) :
    ∃ z, x >>> s = ok z ∧ Std.U64.wrapping_shr x (IScalar.hcast .U32 s) = z ∧ z.val = x.val / 2 ^ s.toNat := by
  refine ⟨_,Straight.shr x s h,Straight.shrU64 x s h,?_⟩
  change (x.bv >>> s.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem floor (x : Std.I128) (s : Std.U32) (h : s.val < 128) :
    ∃ z, x >>> s = ok z ∧ Std.I128.wrapping_shr x s = z ∧ z.val = x.val / ((2 ^ s.val : Nat) : Int) := by
  refine ⟨⟨x.bv.sshiftRight s.val⟩,?_,
    (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.sshiftRight (Nat.mod_eq_of_lt h)),?_⟩
  · change IScalar.shiftRight x s.val = _
    simp only [IScalar.shiftRight,show s.val < IScalarTy.I128.numBits from h,ite_true]
  · change (x.bv.sshiftRight s.val).toInt = _
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl

theorem power (s : Std.U32) (h : s.val < 64) :
    ∃ z, 1#u64 <<< s = ok z ∧ Std.U64.wrapping_shl 1#u64 s = z ∧ z.val = 2 ^ s.val := by
  refine ⟨_,Straight.shlBy _ s h,Straight.shlU64By _ s h,?_⟩
  change (1#64 <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt (by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) h)).trans (Nat.one_mul _)

theorem mask64 (x m : Std.U64) (k : Nat) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  rw [UScalar.val_and,h,Nat.and_two_pow_sub_one_eq_mod]

theorem mask32 (x m : Std.U32) (k : Nat) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  rw [UScalar.val_and,h,Nat.and_two_pow_sub_one_eq_mod]

/-- Add to an immediate that counts units of `2^s` bytes, within its page. -/
theorem imm12_word (w : Std.U32) (offset : Std.U64) (s : Std.U32) (h : s.val ≤ 7) :
    ∃ r, arm64.imm12_word w offset s = ok r ∧
      r.val = insert w.val 10 12 ((offset.val % 4096 / 2 ^ s.val + bits w.val 10 12) % 2 ^ (12 - s.val)) := by
  have m := mask64 offset 4095#u64 12 (by decide)
  obtain ⟨a,p1,p1',v1⟩ := right64 (offset &&& 4095#u64) s (by omega)
  have small : a.val < 4096 := by
    rw [v1,m]; exact (Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by decide))
  have cut : (UScalar.cast .U32 a).val = a.val := by
    change (a.bv.setWidth 32).toNat = a.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (small.trans (by decide))
  obtain ⟨b,p2,p2',v2⟩ := right32I w 10#i32 (by decide)
  have m2 := mask32 b 4095#u32 12 (by decide)
  obtain ⟨c,p3,p3',v3⟩ := Straight.plus32 (UScalar.cast .U32 a) (b &&& 4095#u32) (by
    rw [cut,m2]; have : Std.U32.max = 2 ^ 32 - 1 := by simp [U32.max,U32.numBits]
    omega)
  obtain ⟨d,p4,p4',v4⟩ := right32 4095#u32 s (by omega)
  have top : d.val = 2 ^ (12 - s.val) - 1 := by
    rw [v4]; change 4095 / _ = _
    generalize s.val = k at h
    interval_cases k <;> rfl
  have m3 := mask32 c d _ top
  obtain ⟨r,p5,v5⟩ := patch_field w (c &&& d) 10#u32 12#u32 (.inl ⟨rfl,rfl⟩)
  refine ⟨r,by follow [arm64.imm12_word,p1,p1',p2,p2',p3,p3',p4,p4',p5],v5.trans ?_⟩
  rw [m3,v3,cut,m2,v1,m,v2]
  rfl

theorem minus32 (x y : Std.U32) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ Std.U32.wrapping_sub x y = z ∧
    z.val = x.val - y.val := Straight.minus32 x y h

/-- The scale of a load or store as Rust computes it. -/
theorem access_scale (w : Std.U32) :
    ∃ a s, w >>> 30#i32 = ok a ∧ Std.U32.wrapping_shr w (IScalar.hcast .U32 30#i32) = a ∧
      a + (if w &&& 75497472#u32 = 75497472#u32 then 4#u32 else 0#u32) = ok s ∧
      Std.U32.wrapping_add a (if w &&& 75497472#u32 = 75497472#u32 then 4#u32 else 0#u32) = s ∧
      s.val = PeLink.Reloc.scale w.val ∧ s.val ≤ 7 := by
  obtain ⟨a,p1,p1',v1⟩ := right32I w 30#i32 (by decide)
  have small : w.bv.toNat < 2 ^ 32 := w.bv.isLt
  have lt : a.val < 4 := by rw [v1]; change w.bv.toNat / 2 ^ 30 < 4; omega
  have both : w &&& 75497472#u32 = 75497472#u32 ↔ bits w.val 23 1 = 1 ∧ bits w.val 26 1 = 1 := by
    have bit : ∀ k, (bits w.val k 1 = 1 ↔ w.bv.getLsbD k = true) := by
      intro k
      change w.bv.toNat / 2 ^ k % 2 ^ 1 = 1 ↔ w.bv.toNat.testBit k = true
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp
    rw [bit,bit,UScalar.eq_equiv_bv_eq]
    change w.bv &&& 75497472#32 = 75497472#32 ↔ _
    constructor
    · intro h
      have a := congrArg (·.getLsbD 23) h
      have b := congrArg (·.getLsbD 26) h
      simp only [BitVec.getLsbD_and] at a b
      exact ⟨by simpa using a,by simpa using b⟩
    · intro ⟨h,h'⟩
      refine BitVec.eq_of_getLsbD_eq fun k (hk : k < 32) => ?_
      interval_cases k <;> simp_all
  have top : Std.U32.max = 2 ^ 32 - 1 := by simp [U32.max,U32.numBits]
  by_cases wide : w &&& 75497472#u32 = 75497472#u32
  · obtain ⟨s,p2,p2',v2⟩ := Straight.plus32 a 4#u32 (by change a.val + 4 ≤ _; omega)
    change s.val = a.val + 4 at v2
    refine ⟨a,s,p1,p1',by simp only [wide,ite_true,p2],by simp only [wide,ite_true,p2'],?_,by omega⟩
    rw [PeLink.Reloc.scale,ite_eq_left (both.mp wide),v2,v1]
    change w.bv.toNat / 2 ^ 30 + 4 = w.bv.toNat / 2 ^ 30 % 2 ^ 2 + 4
    omega
  · obtain ⟨s,p2,p2',v2⟩ := Straight.plus32 a 0#u32 (by change a.val + 0 ≤ _; omega)
    change s.val = a.val + 0 at v2
    refine ⟨a,s,p1,p1',by simp only [wide,ite_false,p2],by simp only [wide,ite_false,p2'],?_,by omega⟩
    rw [PeLink.Reloc.scale,ite_eq_right (fun h => wide (both.mpr h)),v2,v1]
    change w.bv.toNat / 2 ^ 30 + 0 = w.bv.toNat / 2 ^ 30 % 2 ^ 2 + 0
    omega

/-- The shapes of the branch fields: byte reach in bits, position and width. -/
def Branch (b l n : Nat) : Prop := (b = 28 ∧ l = 0 ∧ n = 26) ∨ (b = 21 ∧ l = 5 ∧ n = 19) ∨ (b = 16 ∧ l = 5 ∧ n = 14)

end PeRelocWord
