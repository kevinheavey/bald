import ArmGroups

/-! The PC-relative fields of ARM instructions hold any value in their range. -/
open Aeneas Aeneas.Std Result bald_elf_arm_pc
namespace ArmFields
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The instruction bits a field leaves alone. -/
def outside : PcField → BitVec 32
  | .ArmAlu => 0xff3ff000#32
  | .ArmLdr => 0xff7ff000#32
  | .ArmLdrs => 0xff7ff0f0#32
  | .ThumbPc8 => 0xff00#32
  | .ThumbAdr => 0x8f00fb0f#32
  | .ThumbLdr => 0xf000ff7f#32

/-- The magnitudes a signed field can hold. -/
def Holds : PcField → Nat → Prop
  | .ArmAlu, m => ∃ b s, b < 256 ∧ s ≤ 12 ∧ m = b * 4^s
  | .ArmLdrs, m => m < 2^8
  | .ThumbPc8, _ => False
  | _, m => m < 2^12

/-- The values a field can hold. The 16-bit Thumb field holds words from -4. -/
def Fits : PcField → Int → Prop
  | .ThumbPc8, x => -4 ≤ x ∧ x ≤ 1016 ∧ x % 4 = 0
  | f, x => Holds f x.natAbs

private theorem signed_val (n : Bool) (m : Std.U32) :
    ∃ r, signed n m = ok r ∧ r.val = if n then -(m.val : Int) else m.val := by
  have small := m.hBounds
  have wide : (core.convert.num.FromI64U32.from m).val = m.val := by
    have := core.convert.num.FromI64U32.from_val_eq m
    exact this
  cases n with
  | false => exact ⟨_,rfl,wide⟩
  | true =>
    simp only [signed,lift,bind_ok,ite_true]
    generalize core.convert.num.FromI64U32.from m = x at *
    first
      | exact ⟨_,rfl,by
          rw [Std.I64.wrapping_neg_val_eq,wide]
          apply Int.bmod_eq_of_le <;> scalar_tac⟩
      | obtain ⟨r,run,eq⟩ := Straight.result (IScalar.neg_step x (by scalar_tac))
        exact ⟨r,run,by rw [eq,wide]⟩

private theorem same {a b : Bool} {x y : Std.U32} (h : a = b) (e : x.bv = y.bv) : signed a x = signed b y := by
  rw [h,(UScalar.eq_equiv_bv_eq _ _).mpr e]

private theorem absent (x : Std.U32) (c : BitVec 32) (h : x.bv = c) : decide (x = 0#u32) = decide (c = 0#32) := by
  rw [← h]
  exact decide_eq_decide.mpr (UScalar.eq_equiv_bv_eq x 0#u32)

private theorem present (x : Std.U32) (c : BitVec 32) (h : x.bv = c) : (x != 0#u32) = !decide (c = 0#32) := by
  rw [← absent x c h,bne,beq_eq_decide]

private theorem narrow (n : Nat) (m : Std.U32) (h : m.val < 2^n) :
    ∃ a : BitVec n, m = ⟨a.setWidth 32⟩ := by
  refine ⟨m.bv.setWidth n,(UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq ?_)⟩
  have big := m.bv.isLt
  change m.bv.toNat < 2^n at h
  change m.bv.toNat = (BitVec.setWidth 32 (BitVec.setWidth n m.bv)).toNat
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt big]

/-- Encoding a sign and magnitude leaves the other bits, and reading returns both. -/
private def Encodes (f : PcField) (word : Std.U32) (n : Bool) (m : Std.U32) : Prop :=
  ∃ w, PcField.encode f word n m = ok w ∧ w.bv &&& outside f = word.bv &&& outside f ∧
    PcField.read f w = signed n m

private theorem ldr (word : Std.U32) (n : Bool) (m : Std.U32) (h : m.val < 2^12) : Encodes .ArmLdr word n m := by
  obtain ⟨a,rfl⟩ := narrow 12 m h
  cases n
  · refine ⟨_,by straight [PcField.encode,PcField.keep,core.convert.num.FromU32Bool.from],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (absent _ 8388608#32 (by bitwise using trivial)) (by bitwise using trivial)
  · refine ⟨_,by straight [PcField.encode,PcField.keep,core.convert.num.FromU32Bool.from],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (absent _ 0#32 (by bitwise using trivial)) (by bitwise using trivial)

private theorem ldrs (word : Std.U32) (n : Bool) (m : Std.U32) (h : m.val < 2^8) : Encodes .ArmLdrs word n m := by
  obtain ⟨a,rfl⟩ := narrow 8 m h
  cases n
  · refine ⟨_,by straight [PcField.encode,PcField.keep,core.convert.num.FromU32Bool.from],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (absent _ 8388608#32 (by bitwise using trivial)) (by bitwise using trivial)
  · refine ⟨_,by straight [PcField.encode,PcField.keep,core.convert.num.FromU32Bool.from],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (absent _ 0#32 (by bitwise using trivial)) (by bitwise using trivial)

private theorem thumbLdr (word : Std.U32) (n : Bool) (m : Std.U32) (h : m.val < 2^12) :
    Encodes .ThumbLdr word n m := by
  obtain ⟨a,rfl⟩ := narrow 12 m h
  cases n
  · refine ⟨_,by straight [PcField.encode,PcField.keep,core.convert.num.FromU32Bool.from],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (absent _ 128#32 (by bitwise using trivial)) (by bitwise using trivial)
  · refine ⟨_,by straight [PcField.encode,PcField.keep,core.convert.num.FromU32Bool.from],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (absent _ 0#32 (by bitwise using trivial)) (by bitwise using trivial)

private theorem thumbAdr (word : Std.U32) (n : Bool) (m : Std.U32) (h : m.val < 2^12) :
    Encodes .ThumbAdr word n m := by
  obtain ⟨a,rfl⟩ := narrow 12 m h
  cases n
  · refine ⟨_,by straight [PcField.encode,PcField.keep,Bool.false_eq_true,ite_false],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (present _ 0#32 (by bitwise using trivial)) (by bitwise using trivial)
  · refine ⟨_,by straight [PcField.encode,PcField.keep,ite_true],
      by bitwise [outside] using trivial,?_⟩
    straight [PcField.read]
    exact same (present _ 160#32 (by bitwise using trivial)) (by bitwise using trivial)

/-- The immediate `rotated_imm` makes. -/
private def rotated (v : BitVec 32) : BitVec 32 :=
  if ArmGroups.skipped v < 24 then
    (BitVec.ofNat 32 (ArmGroups.skipped v + 8) <<< 7) ||| (v.rotateRight (24 - ArmGroups.skipped v) &&& 255#32)
  else v

private theorem imm (v : Std.U32) : rotated_imm v = ok ⟨rotated v.bv⟩ := by
  have a := ArmGroups.skip v
  simp only [rotated_imm,lift,bind_ok,rotated]
  generalize core.num.U32.leading_zeros v &&& ~~~1#u32 = z at *
  rw [← a]
  by_cases h : z.val < 24
  · obtain ⟨p,up,wrapUp,pv⟩ := Straight.plus32 z 8#u32 (by scalar_tac)
    obtain ⟨q,down,wrapDown,qv⟩ := Straight.minus32 24#u32 z (by scalar_tac)
    have small : z < 24#u32 := by scalar_tac
    simp only [small,ite_true,h]
    first
      | rw [up,down]
      | rw [wrapUp,wrapDown]
    straight [core.num.U32.rotate_right,UScalar.rotate_right]
    have pe : p = ⟨BitVec.ofNat 32 (z.val + 8)⟩ := by
      rw [UScalar.eq_equiv_bv_eq]
      apply BitVec.eq_of_toNat_eq
      change p.val = (z.val + 8) % 2^32
      rw [pv,Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [pe,qv]
    rfl
  · have big : ¬ z < 24#u32 := by scalar_tac
    simp only [big,ite_false,h]

set_option maxRecDepth 100000 in
private theorem table : ∀ s : Fin 13, ∀ b : Fin 256,
    let v := BitVec.ofNat 32 (b.val * 4^s.val)
    (rotated v &&& 255#32).rotateRight (((rotated v >>> 8) &&& 15#32).toNat * 2) = v ∧
      rotated v = ((rotated v).setWidth 12).setWidth 32 := by
  decide +kernel

private theorem alu (word : Std.U32) (n : Bool) (m : Std.U32) (h : Holds .ArmAlu m.val) : Encodes .ArmAlu word n m := by
  obtain ⟨b,s,hb,hs,value⟩ := h
  have mb : m.bv = BitVec.ofNat 32 (b * 4^s) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← value]
    exact (Nat.mod_eq_of_lt m.bv.isLt).symm
  obtain ⟨turned,short⟩ := table ⟨s,by omega⟩ ⟨b,hb⟩
  simp only [← mb] at turned short
  generalize e : (rotated m.bv).setWidth 12 = a at short
  rw [short] at turned
  have read (w : Std.U32) (low : w.bv &&& 255#32 = a.setWidth 32 &&& 255#32)
      (turn : w.bv >>> 8 &&& 15#32 = a.setWidth 32 >>> 8 &&& 15#32) (sign : (w &&& 4194304#u32 != 0#u32) = n) :
      PcField.read .ArmAlu w = signed n m := by
    obtain ⟨z,run,wrap,zv⟩ := Straight.times32 (⟨w.bv >>> 8⟩ &&& 15#u32) 2#u32 (by
      have : (⟨w.bv >>> 8⟩ &&& 15#u32 : Std.U32).val ≤ 15 := Nat.and_le_right
      scalar_tac)
    straight [PcField.read]
    first
      | erw [run,bind_ok]
      | erw [wrap]
    refine same sign ?_
    change (w.bv &&& 255#32).rotateRight z.val = m.bv
    rw [zv,low]
    change BitVec.rotateRight _ ((w.bv >>> 8 &&& 15#32).toNat * 2) = _
    rw [turn]
    exact turned
  cases n
  · refine ⟨_,by straight [PcField.encode,PcField.keep,imm,short,Bool.false_eq_true,ite_false],
      by bitwise [outside] using trivial,?_⟩
    exact read _ (by bitwise using trivial) (by bitwise using trivial) (present _ 0#32 (by bitwise using trivial))
  · refine ⟨_,by straight [PcField.encode,PcField.keep,imm,short,ite_true],
      by bitwise [outside] using trivial,?_⟩
    exact read _ (by bitwise using trivial) (by bitwise using trivial)
      (present _ 4194304#32 (by bitwise using trivial))

private theorem encodes (f : PcField) (word : Std.U32) (n : Bool) (m : Std.U32) (h : Holds f m.val) :
    Encodes f word n m := by
  cases f with
  | ArmAlu => exact alu word n m h
  | ArmLdr => exact ldr word n m h
  | ArmLdrs => exact ldrs word n m h
  | ThumbPc8 => exact h.elim
  | ThumbAdr => exact thumbAdr word n m h
  | ThumbLdr => exact thumbLdr word n m h

/-- A sign and any magnitude the field holds survive, even a negative zero,
which reads as zero. -/
theorem encode_round_trip (f : PcField) (word : Std.U32) (n : Bool) (m : Std.U32) (h : Holds f m.val) :
    ∃ w r, PcField.encode f word n m = ok w ∧ w.bv &&& outside f = word.bv &&& outside f ∧
      PcField.read f w = ok r ∧ r.val = if n then -(m.val : Int) else m.val := by
  obtain ⟨w,run,keep,read⟩ := encodes f word n m h
  obtain ⟨r,done,value⟩ := signed_val n m
  exact ⟨w,r,run,keep,read.trans done,value⟩

private theorem write_signed (f : PcField) (word x : Std.U32) (h : f ≠ .ThumbPc8) :
    ∃ m, m.val = x.bv.toInt.natAbs ∧ PcField.write f word x = PcField.encode f word (decide (x.bv.toInt < 0)) m := by
  obtain ⟨m,run,value⟩ := Straight.result (core.num.I32.unsigned_abs.step_spec (UScalar.hcast .I32 x))
  have same : (UScalar.hcast .I32 x : Std.I32).val = x.bv.toInt := by
    change (x.bv.setWidth 32).toInt = _
    rw [BitVec.setWidth_eq]
  rw [same] at value
  refine ⟨m,value,?_⟩
  have sign : decide ((UScalar.hcast .I32 x : Std.I32) < 0#i32) = decide (x.bv.toInt < 0) := by
    rw [← same]
    rfl
  have other : PcField.Insts.CoreCmpPartialEqPcField.eq f .ThumbPc8 = ok false := by
    cases f <;> first
      | exact absurd rfl h
      | simp [PcField.Insts.CoreCmpPartialEqPcField.eq,Discriminant.read_discriminant,PcField.read_discriminant]
  simp only [PcField.write,other,lift,bind_ok,Bool.false_eq_true,ite_false,run,sign]

private theorem words : ∀ j : Fin 256, let x := BitVec.ofNat 32 (4 * j.val) - 4#32
    ((((x &&& 1020#32) >>> 2 <<< 2) + 4#32 &&& 1023#32).toNat : Int) - 4 = x.toInt ∧
      ((x &&& 1020#32) >>> 2 <<< 2).toNat ≤ 1020 := by
  decide +kernel

private theorem pc8 (word x : Std.U32) (h : Fits .ThumbPc8 x.bv.toInt) :
    ∃ w r, PcField.write .ThumbPc8 word x = ok w ∧ w.bv &&& outside .ThumbPc8 = word.bv &&& outside .ThumbPc8 ∧
      PcField.read .ThumbPc8 w = ok r ∧ r.val = x.bv.toInt := by
  obtain ⟨lo,hi,whole⟩ := h
  obtain ⟨j,hj⟩ : ∃ j : Fin 256, x.bv = BitVec.ofNat 32 (4 * j.val) - 4#32 := by
    refine ⟨⟨((x.bv.toInt + 4) / 4).toNat,by omega⟩,BitVec.eq_of_toInt_eq ?_⟩
    have : BitVec.ofNat 32 (4 * ((x.bv.toInt + 4) / 4).toNat) = BitVec.ofInt 32 (x.bv.toInt + 4) := by
      rw [← BitVec.ofInt_natCast]
      congr 1
      omega
    change _ = (BitVec.ofNat 32 (4 * ((x.bv.toInt + 4) / 4).toNat) - 4#32).toInt
    rw [this,BitVec.toInt_sub,BitVec.toInt_ofInt]
    change _ = ((x.bv.toInt + 4).bmod (2^32) - 4).bmod (2^32)
    rw [Int.bmod_eq_of_le (n := x.bv.toInt + 4) (by omega) (by omega),Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  obtain ⟨table,small⟩ := words j
  rw [← hj] at table small
  have eq : PcField.Insts.CoreCmpPartialEqPcField.eq .ThumbPc8 .ThumbPc8 = ok true := by
    simp [PcField.Insts.CoreCmpPartialEqPcField.eq,Discriminant.read_discriminant,PcField.read_discriminant]
  have read (w : Std.U32) (low : (w.bv &&& 65535#32 &&& 255#32) = (x.bv &&& 1020#32) >>> 2) :
      ∃ r, PcField.read .ThumbPc8 w = ok r ∧ r.val = x.bv.toInt := by
    obtain ⟨z,run,wrap,_⟩ := Straight.plus32 ⟨(w &&& 65535#u32 &&& 255#u32).bv <<< 2⟩ 4#u32 (by
      change ((w.bv &&& 65535#32 &&& 255#32) <<< 2).toNat + 4 ≤ _
      rw [low]
      scalar_tac)
    have zb : (z &&& 1023#u32).val = ((((x.bv &&& 1020#32) >>> 2 <<< 2) + 4#32) &&& 1023#32).toNat := by
      rw [← wrap,← low]
      rfl
    have wide : (core.convert.num.FromI64U32.from (z &&& 1023#u32)).val = (z &&& 1023#u32).val :=
      core.convert.num.FromI64U32.from_val_eq _
    have limit : (z &&& 1023#u32).val ≤ 1023 := Nat.and_le_right
    straight [PcField.read]
    first
      | erw [run,bind_ok]
      | erw [wrap]
    rw [← table,← zb]
    generalize core.convert.num.FromI64U32.from (z &&& 1023#u32) = y at *
    first
      | exact ⟨_,rfl,by
          rw [Std.I64.wrapping_sub_val_eq,wide]
          apply Int.bmod_eq_of_le <;> scalar_tac⟩
      | obtain ⟨r,run,eq⟩ := Straight.result (IScalar.sub_spec (x := y) (y := 4#i64) (by scalar_tac) (by scalar_tac))
        exact ⟨r,run,by rw [eq,wide]; rfl⟩
  let w : Std.U32 := word &&& 65280#u32 ||| ⟨(x &&& 1020#u32).bv >>> 2⟩
  obtain ⟨r,done,value⟩ := read w (by bitwise [w] using trivial)
  exact ⟨w,r,by straight [PcField.write,eq,PcField.keep,ite_true],by bitwise [w,outside] using trivial,done,value⟩

/-- Writing a value the field can hold leaves the other bits, and reading returns the value. -/
theorem write_round_trip (f : PcField) (word x : Std.U32) (h : Fits f x.bv.toInt) :
    ∃ w r, PcField.write f word x = ok w ∧ w.bv &&& outside f = word.bv &&& outside f ∧
      PcField.read f w = ok r ∧ r.val = x.bv.toInt := by
  by_cases e : f = .ThumbPc8
  · subst e
    exact pc8 word x h
  obtain ⟨m,value,write⟩ := write_signed f word x e
  have holds : Holds f m.val := by
    rw [value]
    cases f <;> first
      | exact absurd rfl e
      | exact h
  obtain ⟨w,r,run,keep,read,back⟩ := encode_round_trip f word (decide (x.bv.toInt < 0)) m holds
  refine ⟨w,r,write.trans run,keep,read,?_⟩
  rw [back,value]
  simp only [decide_eq_true_eq]
  split <;> omega

#print axioms encode_round_trip
#print axioms write_round_trip

end ArmFields
