import MachoRelocBytes
import MachoWords
import MachoLinkReloc

/-! The words that Bald stores for arm64 instructions and signed distances are
those of the reference's `Form.write`, and both refuse the same. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field
open MachoLink.Reloc (Form insert pageOf fits)
namespace MachoRelocWords
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- Run branch-free code, but keep its shifts of variables for lemmas. -/
macro "walk" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := decide) only [$fs,*,lift,bind_ok,bind_tc_ok,Straight.sal,Straight.holds,WideInts.window,
    decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]
  try rfl))

/-- An equation between vectors of 32 or 64 bits, one bit at a time. -/
macro "bits" : tactic => `(tactic| (
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  interval_cases k <;> simp))

/-- Bald's answer is the reference's number, or both refuse. -/
def Gives {E α : Type} (value : α → Nat) (r : core.result.Result α (Failure E)) (x : CoreLink.Result Nat) : Prop :=
  match x with
  | .ok v => ∃ w, r = .Ok w ∧ value w = v
  | .error _ => ∃ e, r = .Err e

variable {E : Type}

theorem gives {α} {value : α → Nat} {w : α} {x : CoreLink.Result Nat} (h : x = .ok (value w)) :
    Gives (E := E) value (.Ok w) x := by rw [h]; exact ⟨w,rfl,rfl⟩

theorem refuses {α} {value : α → Nat} {e : Failure E} {x : CoreLink.Result Nat} (h : ∀ v, x ≠ .ok v) :
    Gives value (.Err e) x := by
  cases x with
  | ok v => exact absurd rfl (h v)
  | error _ => exact ⟨e,rfl⟩

theorem distance_is (a b : Std.U64) : ∃ d, distance a b = ok d ∧ d.val = (a.val : Int) - b.val := by
  obtain ⟨va,_,_⟩ := WideInts.nat64 a
  obtain ⟨vb,_,_⟩ := WideInts.nat64 b
  obtain ⟨d,p,p',v⟩ := WideInts.minus _ _ va vb (by omega)
  exact ⟨d,by simp only [distance,lift,bind_ok,p,p'],v⟩

theorem signed32_is (v : Std.I128) : ∃ r, signed32 E v = ok r ∧
    Gives (·.val) r (if fits 32 v.val then .ok (BitVec.ofInt 32 v.val).toNat else .error "") := by
  have lo : (Std.I128.wrapping_neg (Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 31#i32))).val = -2147483648 := by decide
  have hi : (Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 31#i32)).val = 2147483648 := by decide
  have same : decide (-2147483648 ≤ v.val ∧ v.val < 2147483648) = fits 32 v.val := rfl
  cases h : fits 32 v.val
  · exact ⟨_,by walk [signed32,lo,hi,same,h],refuses (by simp)⟩
  · exact ⟨_,by walk [signed32,lo,hi,same,h],
      gives (by rw [MachoRelocBytes.cut32]; rfl)⟩

/-- `patch_field` for the two fields that relocations use. -/
theorem patch_field (w v : Std.U32) (l n : Std.U32) (m : Nat)
    (shape : (l = 0#u32 ∧ n = 26#u32 ∧ m = 26) ∨ (l = 10#u32 ∧ n = 12#u32 ∧ m = 12)) :
    ∃ r, bald_aarch64_encoding.patch_field w l n v = ok r ∧ r.bv = insert w.bv l.val (v.bv.setWidth m) := by
  have shl (x : Std.U32) (s : Std.U32) (h : s.val < 32) : Std.U32.wrapping_shl x s = ⟨x.bv <<< s.val⟩ :=
    (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt h))
  rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    refine ⟨_,by
      simp (disch := decide) only [bald_aarch64_encoding.patch_field,lift,bind_ok,Straight.holds,Straight.sub,
        Straight.shlBy,Straight.shlU64By,shl]
      rfl,?_⟩
  · change w.bv &&& ~~~(0x3ffffff#32 <<< 0) ||| (v.bv &&& 0x3ffffff#32) <<< 0 = _
    unfold MachoLink.Reloc.insert
    bits
  · change w.bv &&& ~~~(0xfff#32 <<< 10) ||| (v.bv &&& 0xfff#32) <<< 10 = _
    unfold MachoLink.Reloc.insert
    bits

private theorem old_bits (w : Std.U32) : BitVec.ofNat 32 w.val = w.bv := by
  change BitVec.ofNat 32 w.bv.toNat = w.bv; simp

private theorem back (r : Std.U32) (x : BitVec 32) (h : r.bv = x) : r.val = x.toNat := by rw [← h]; rfl

/-- An exact shift of a number of 128 bits. -/
theorem floor (x : Std.I128) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 128) :
    ∃ z, x >>> s = ok z ∧ Std.I128.wrapping_shr x (IScalar.hcast .U32 s) = z ∧ z.val = x.val / ((2 ^ s.toNat : Nat) : Int) := by
  have run := Straight.sar x s h
  refine ⟨_,run,?_,?_⟩
  · have hi : s.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
    have count : (IScalar.hcast .U32 s).val % 128 = s.toNat := by
      rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt h.1 hi]; exact Nat.mod_eq_of_lt h.2
    exact (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.sshiftRight count)
  · change (x.bv.sshiftRight s.toNat).toInt = _
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl

private theorem low_part (v : Std.I128) (m : Nat) (h : m ≤ 32) :
    (IScalar.hcast .U32 v).bv.setWidth m = BitVec.ofInt m v.val := by
  change (v.bv.signExtend 32).setWidth m = BitVec.ofInt m v.bv.toInt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend]
  have : BitVec.ofInt m v.bv.toInt = v.bv.signExtend m := rfl
  rw [this,BitVec.getLsbD_signExtend]
  simp [hi,show i < 32 by omega]

private theorem quarter (v : Std.I128) : v &&& 3#i128 = 0#i128 ↔ v.val % 4 = 0 := by
  rw [IScalar.eq_equiv_bv_eq]
  change v.bv &&& 3#128 = 0#128 ↔ v.bv.toInt % 4 = 0
  have low : (v.bv &&& 3#128).toNat = v.bv.toNat % 4 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [BitVec.toNat_inj.symm,low,BitVec.toInt_eq_toNat_cond]
  change _ = 0 ↔ _
  split_ifs <;> omega

/-- The distance in a branch. -/
theorem branch_is (old : Std.U32) (place target : Std.U64) (kind : MachoLink.Reloc.isBranch old.bv = true) :
    ∃ r, arm64.branch E old place target = ok r ∧ Gives (·.val) r (Form.branch.write old.val place.val target.val) := by
  obtain ⟨d,far,vd⟩ := distance_is target place
  have lo : (Std.I128.wrapping_neg (Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 27#i32))).val = -134217728 := by decide
  have hi : (Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 27#i32)).val = 134217728 := by decide
  have near_only := @MachoWords.branch_only old.val
  by_cases near : -134217728 ≤ d.val ∧ d.val < 134217728
  · by_cases aligned : d.val % 4 = 0
    · obtain ⟨q,p,p',vq⟩ := floor d 2#i32 (by decide)
      obtain ⟨r,run,is⟩ := patch_field old (IScalar.hcast .U32 q) 0#u32 26#u32 26 (.inl ⟨rfl,rfl,rfl⟩)
      have zero := (quarter d).mpr aligned
      refine ⟨_,by walk [arm64.branch,far,lo,hi,near,and_self,zero,p,p',run,bne_self_eq_false],gives ?_⟩
      have fit : fits 26 (d.val / 4) = true := by
        simp only [fits,decide_eq_true_eq]; change -33554432 ≤ _ ∧ _ < 33554432; omega
      have al : (d.val % 4 == 0) = true := by simpa using aligned
      simp only [Form.write,old_bits,kind,← vd,al,fit]
      change Except.ok _ = Except.ok _
      rw [back _ _ is,low_part _ _ (by decide),vq]; rfl
    · have zero : (d &&& 3#i128 != 0#i128) = true := bne_iff_ne.mpr (fun h => aligned ((quarter d).mp h))
      refine ⟨_,by walk [arm64.branch,far,lo,hi,near,and_self,zero],
        refuses fun v h => ?_⟩
      have := near_only h; omega
  · refine ⟨_,by walk [arm64.branch,far,lo,hi,near],
      refuses fun v h => ?_⟩
    have := near_only h; omega

private theorem cleared (x : Std.U64) : (x &&& ~~~4095#u64).val = x.val - x.val % 4096 := by
  have same : x.bv &&& ~~~4095#64 = x.bv >>> 12 <<< 12 := by bits
  change (x.bv &&& ~~~4095#64).toNat = x.bv.toNat - x.bv.toNat % 4096
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  rw [same,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  change x.bv.toNat / 4096 * 4096 % 2 ^ 64 = _
  omega

private theorem patch_adr (w : Std.U32) (q : Std.I128) :
    ∃ r, bald_aarch64_encoding.patch_adr w (IScalar.cast .I64 q) = ok r ∧
      r.bv = (w.bv &&& 0x9f00001f#32) ||| ((q.bv.signExtend 32 &&& 3#32) <<< 29) |||
        (((q.bv.signExtend 32 >>> 2) &&& 0x7ffff#32) <<< 5) := by
  have cut : (IScalar.hcast .U32 (IScalar.cast .I64 q)).bv = q.bv.signExtend 32 := by
    change (q.bv.signExtend 64).signExtend 32 = _
    refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
    interval_cases k <;> simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend]
  rw [← cut]
  exact ⟨_,by straight [bald_aarch64_encoding.patch_adr],rfl⟩

/-- The page distance in an ADRP. -/
theorem page_is (old : Std.U32) (place target : Std.U64) (kind : MachoLink.Reloc.isAdrp old.bv = true) :
    ∃ r, arm64.page E old place target = ok r ∧ Gives (·.val) r (Form.page.write old.val place.val target.val) := by
  obtain ⟨d,far,vd⟩ := distance_is (target &&& ~~~4095#u64) (place &&& ~~~4095#u64)
  obtain ⟨q,p,p',vq⟩ := floor d 12#i32 (by decide)
  have lo : (Std.I128.wrapping_neg (Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 20#i32))).val = -1048576 := by decide
  have hi : (Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 20#i32)).val = 1048576 := by decide
  have units : q.val = (pageOf target.val - pageOf place.val) / 4096 := by
    rw [vq,vd,cleared,cleared]
    change _ / 4096 = _
    unfold pageOf
    omega
  by_cases near : -1048576 ≤ q.val ∧ q.val < 1048576
  · obtain ⟨r,run,is⟩ := patch_adr old q
    refine ⟨_,by walk [arm64.page,far,lo,hi,p,p',near,and_self,run],gives ?_⟩
    refine MachoWords.page (word := r.bv) (base := old.bv) (by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; exact kind) ?_ ?_
      (units ▸ near)
    · rw [is]; bits
    · rw [is,← units]
      change _ = q.bv.signExtend 21
      refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
      simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
      interval_cases k <;> simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend]
  · refine ⟨_,by walk [arm64.page,far,lo,hi,p,p',near],
      refuses fun v h => ?_⟩
    have := MachoWords.page_only h
    omega

private theorem scale_table (x : BitVec 32) (s : Nat) (h : MachoLink.Reloc.scale x = some s) :
    s ≤ 4 ∧ ((x &&& 0x1fc00000#32 = 0x11000000#32 ∧ s = 0) ∨
      (x &&& 0x3b000000#32 = 0x39000000#32 ∧
        ((x &&& 0x04800000#32 = 0x04800000#32 ∧ (x >>> 30).toNat = 0 ∧ s = 4) ∨
          (x &&& 0x04800000#32 ≠ 0x04800000#32 ∧ s = (x >>> 30).toNat)))) := by
  have top : (x >>> 30).toNat < 4 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := x.isLt; omega
  unfold MachoLink.Reloc.scale at h
  split at h
  · cases h; exact ⟨by decide,.inl ⟨‹_›,rfl⟩⟩
  · split at h
    · split at h
      · dsimp only at h
        split at h
        · cases h; exact ⟨by decide,.inr ⟨‹_›,.inl ⟨‹_›,‹_›,rfl⟩⟩⟩
        · cases h
      · cases h; exact ⟨by omega,.inr ⟨‹_›,.inr ⟨‹_›,rfl⟩⟩⟩
    · cases h

/-- The unit of a 12-bit field, for every instruction that the reference knows. -/
theorem scale_is (old : Std.U32) (s : Nat) (h : MachoLink.Reloc.scale old.bv = some s) :
    ∃ r, bald_aarch64_encoding.imm12_scale old = ok r ∧ r.val = s ∧ s ≤ 4 := by
  obtain ⟨small,shape⟩ := scale_table _ _ h
  have size : ((old.bv >>> 30) &&& 3#32) = old.bv >>> 30 := by bits
  rcases shape with ⟨add,rfl⟩ | ⟨access,shape⟩
  · have other : old &&& 989855744#u32 ≠ 956301312#u32 := by
      intro h
      have a := congrArg (·.getLsbD 27) add
      have b := congrArg (fun x : Std.U32 => x.bv.getLsbD 27) h
      simp [Straight.bvAnd] at a b
      simp_all
    exact ⟨0#u32,by walk [bald_aarch64_encoding.imm12_scale,bne_iff_ne.mpr other],rfl,small⟩
  · have this : (old &&& 989855744#u32 != 956301312#u32) = false := by
      rw [bne_eq_false_iff_eq]; exact (UScalar.eq_equiv_bv_eq _ _).mpr access
    have top (k : Nat) : (old.bv >>> k) &&& 1#32 = if old.bv.getLsbD k then 1#32 else 0#32 := by
      refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
      rcases j with _ | j
      · split <;> simp_all
      · split <;> simp [BitVec.getLsbD_one]
    have wide : (old.bv &&& 0x04800000#32 = 0x04800000#32) ↔ old.bv.getLsbD 23 = true ∧ old.bv.getLsbD 26 = true := by
      constructor
      · intro h
        have a := congrArg (·.getLsbD 23) h
        have b := congrArg (·.getLsbD 26) h
        simpa using And.intro a b
      · rintro ⟨a,b⟩
        refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
        interval_cases k <;> simp_all
    simp only [ne_eq,wide] at shape
    have run : ∃ r, bald_aarch64_encoding.imm12_scale old = ok r ∧ r.bv = if old.bv.getLsbD 26 then
        (if old.bv.getLsbD 23 then 1#32 else 0#32) <<< 2 ||| old.bv >>> 30 else old.bv >>> 30 := by
      have test : (⟨old.bv >>> (26#i32 : Std.I32).toNat⟩ : Std.U32) &&& 1#u32 = 1#u32 ↔ old.bv.getLsbD 26 = true := by
        rw [UScalar.eq_equiv_bv_eq]
        change (old.bv >>> 26) &&& 1#32 = 1#32 ↔ _
        rw [top]; split <;> simp_all
      cases v : old.bv.getLsbD 26
      · rw [v] at test
        refine ⟨_,by straight [bald_aarch64_encoding.imm12_scale,this,Bool.false_eq_true,test,ite_false],?_⟩
        simpa using size
      · rw [v] at test
        refine ⟨_,by straight [bald_aarch64_encoding.imm12_scale,this,Bool.false_eq_true,test,ite_false,ite_true],?_⟩
        change ((old.bv >>> 23 &&& 1#32) <<< 2) ||| (old.bv >>> 30 &&& 3#32) = _
        rw [top,size]; rfl
    obtain ⟨r,run,is⟩ := run
    refine ⟨r,run,?_,small⟩
    change r.bv.toNat = s
    rw [is]
    rcases shape with ⟨⟨a,b⟩,z,rfl⟩ | ⟨no,rfl⟩
    · have z : old.bv >>> 30 = 0#32 := BitVec.eq_of_toNat_eq z
      rw [a,b,z]; rfl
    · cases v : old.bv.getLsbD 26
      · rfl
      · have : old.bv.getLsbD 23 = false := by simpa [v] using no
        rw [this]; simp

private theorem power (s : Std.U32) (h : s.val < 32) :
    ∃ z, 1#u32 <<< s = ok z ∧ Std.U32.wrapping_shl 1#u32 s = z ∧ z.val = 2 ^ s.val := by
  refine ⟨_,Straight.shlBy _ s h,(UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u32 : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt h)),?_⟩
  change (1#32 <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt (by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) h)).trans (Nat.one_mul _)

private theorem right (x : Std.U32) (s : Std.U32) (h : s.val < 32) :
    ∃ z, x >>> s = ok z ∧ Std.U32.wrapping_shr x s = z ∧ z.val = x.val / 2 ^ s.val := by
  refine ⟨_,Straight.shrBy x s h,Straight.shrU32By x s h,?_⟩
  change (x.bv >>> s.val).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

private theorem twelve (x : BitVec 32) (n : Nat) (h : x.toNat = n) (small : n < 4096) :
    x = (BitVec.ofInt 12 ((n : Int) / ((2 ^ 0 : Nat) : Int))).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have whole : (n : Int) / ((2 ^ 0 : Nat) : Int) = (n : Int) := by simp
  rw [h,whole,BitVec.ofInt_natCast,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

/-- The low 12 bits of an address, in the instruction that loads a slot or in
the ADD that replaces it. -/
theorem low_is (old : Std.U32) (target : Std.U64) (direct : Bool) (at_ : Int)
    (kind : direct = false → (MachoLink.Reloc.scale old.bv).isSome = true) :
    ∃ r, arm64.low E old target direct = ok r ∧ Gives (·.val) r (MachoLink.Reloc.lower .low direct old.val at_ target.val) := by
  have cut : (UScalar.cast .U32 (target &&& 4095#u64)).val = target.val % 4096 := by
    change ((target.bv &&& 4095#64).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_and]
    have : target.bv.toNat &&& (4095#64).toNat = target.bv.toNat % 4096 := Nat.and_two_pow_sub_one_eq_mod _ 12
    rw [this]; change _ = target.bv.toNat % 4096; omega
  cases direct
  · obtain ⟨s,known⟩ := Option.isSome_iff_exists.mp (kind rfl)
    obtain ⟨c,scaled,vc,small⟩ := scale_is old s known
    obtain ⟨one,p,p',v1⟩ := power c (by omega)
    obtain ⟨m,q,q',vm⟩ := Straight.minus32 one 1#u32 (by rw [v1]; exact Nat.one_le_two_pow)
    obtain ⟨u,g,g',vu⟩ := right (UScalar.cast .U32 (target &&& 4095#u64)) c (by omega)
    obtain ⟨r,run,is⟩ := patch_field old u 10#u32 12#u32 12 (.inr ⟨rfl,rfl,rfl⟩)
    have rest : (UScalar.cast .U32 (target &&& 4095#u64) &&& m).val = target.val % 4096 % 2 ^ s := by
      rw [UScalar.val_and,cut,vm,v1,vc]; exact Nat.and_two_pow_sub_one_eq_mod _ s
    have plain : MachoLink.Reloc.lower .low false old.val at_ target.val = Form.low.write old.bv.toNat at_ target.val := rfl
    have known' : MachoLink.Reloc.scale (BitVec.ofNat 32 old.bv.toNat) = some s := by
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; exact known
    by_cases aligned : target.val % 4096 % 2 ^ s = 0
    · have zero : UScalar.cast .U32 (target &&& 4095#u64) &&& m = 0#u32 := UScalar.eq_of_val_eq (rest.trans aligned)
      refine ⟨_,by walk [arm64.low,scaled,p,p',q,q',g,g',zero,run,bne_self_eq_false],gives ?_⟩
      rw [plain]
      refine MachoWords.low (word := r.bv) s known' (by exact_mod_cast aligned) ?_
      rw [is]
      change _ = insert old.bv 10 (BitVec.ofInt 12 (((target.val % 4096 : Nat) : Int) / ((2 ^ s : Nat) : Int)))
      rw [← Int.natCast_ediv,BitVec.ofInt_natCast]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      congr 1
      change u.val = _
      rw [vu,cut,vc]
    · have zero : (UScalar.cast .U32 (target &&& 4095#u64) &&& m != 0#u32) = true :=
        bne_iff_ne.mpr fun h => aligned (rest.symm.trans (congrArg UScalar.val h))
      refine ⟨_,by walk [arm64.low,scaled,p,p',q,q',zero],refuses fun v h => aligned ?_⟩
      rw [plain] at h
      simp only [Form.write,known'] at h
      have := beq_iff_eq.mp (MachoLink.Reloc.require_then h).1
      exact_mod_cast this
  · by_cases load : old.bv &&& 0xffc00000#32 = 0xf9400000#32
    · have test : (old &&& 4290772992#u32 != 4181721088#u32) = false := by
        rw [bne_eq_false_iff_eq]; exact (UScalar.eq_equiv_bv_eq _ _).mpr load
      refine ⟨_,by straight [arm64.low,test,Bool.false_eq_true,ite_true,ite_false],gives ?_⟩
      have prepared : MachoLink.Reloc.lower .low true old.val at_ target.val =
          Form.low.write (MachoLink.Reloc.compute old.bv).toNat at_ target.val := by
        have is : MachoLink.Reloc.isLoad old.bv = true := beq_iff_eq.mpr load
        simp only [MachoLink.Reloc.lower,MachoLink.Reloc.prepare,old_bits,is]; rfl
      rw [prepared]
      have add : MachoLink.Reloc.scale (BitVec.ofNat 32 (MachoLink.Reloc.compute old.bv).toNat) = some 0 := by
        have : MachoLink.Reloc.compute old.bv &&& 0x1fc00000#32 = 0x11000000#32 := by
          unfold MachoLink.Reloc.compute; bits
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,MachoLink.Reloc.scale]; exact ite_eq_left this
      refine MachoWords.low (word := UScalar.bv (ty := .U32) _) 0 add (by simp) ?_
      change (fun v : BitVec 32 => (0x91000000#32 ||| v <<< 10) ||| (old.bv &&& 1023#32))
        (UScalar.cast .U32 (target &&& 4095#u64)).bv = _
      rw [twelve (UScalar.cast .U32 (target &&& 4095#u64)).bv (target.val % 4096) cut (by omega)]
      rw [show (((target.val % 4096 : Nat) : Int)) = (target.val : Int) % 4096 by omega]
      generalize BitVec.ofInt 12 _ = v
      change (0x91000000#32 ||| v.setWidth 32 <<< 10) ||| (old.bv &&& 1023#32) = _
      unfold MachoLink.Reloc.insert MachoLink.Reloc.compute
      bits
    · have test : (old &&& 4290772992#u32 != 4181721088#u32) = true :=
        bne_iff_ne.mpr fun h => load (congrArg UScalar.bv h)
      refine ⟨_,by straight [arm64.low,test,ite_true],refuses fun v h => ?_⟩
      obtain ⟨w,h,_⟩ := CoreLink.bind_ok.mp h
      have := (MachoLink.Reloc.require_then h).1
      rw [old_bits] at this
      exact load (beq_iff_eq.mp this)

#print axioms branch_is
#print axioms page_is
#print axioms low_is
#print axioms signed32_is

end MachoRelocWords
