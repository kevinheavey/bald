import Straight
import RiscvEncoding

/-! Branch, jump and address-pair fields. The decoders below follow the bit
tables in the RISC-V unprivileged ISA. Each encoder's decoded field is the
displacement for any previous instruction word, and all other bits survive. -/
open Aeneas Aeneas.Std Result bald_riscv_encoding
namespace RiscvBranch
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The set bits of `(1 << n) - 2`. -/
private theorem mask (n i : Nat) (pos : 0 < n) (lim : n < 64) :
    ((1#64 <<< n) - 2#64).getLsbD i = (decide (0 < i) && decide (i < n)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have e : ((1#64 <<< (m+1)) - 2#64).toNat = 2 * (2^m - 1) := by
    have a : 2^m < 2^63 := Nat.pow_lt_pow_right (by omega) (by omega)
    have b : 0 < 2^m := Nat.two_pow_pos m
    simp only [BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,pow_succ]
    omega
  rw [BitVec.getLsbD,e]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ,Nat.mul_div_cancel_left _ (by omega),Nat.testBit_two_pow_sub_one]
    simp

private theorem even (x : BitVec 64) (n : Nat) (pos : 0 < n) (lim : n < 64) :
    x &&& ~~~((1#64 <<< n) - 2#64) = 0#64 ↔ x.toNat % 2 = 0 ∧ x.toNat < 2^n := by
  constructor
  · intro z
    have clear : ∀ i, i < 64 → (i = 0 ∨ n ≤ i) → x.getLsbD i = false := by
      intro i hi ho
      have := congrArg (·.getLsbD i) z
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,mask n i pos lim,BitVec.getLsbD_zero] at this
      rcases ho with rfl|ho <;> simpa [hi,Nat.not_lt.mpr, *] using this
    constructor
    · have := clear 0 (by omega) (by omega)
      simp [BitVec.getLsbD,Nat.testBit_zero] at this
      omega
    · apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_cases c : i < 64
      · exact clear i c (.inr hi)
      · exact BitVec.getLsbD_of_ge x i (by omega)
  · rintro ⟨a,b⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,mask n i pos lim,BitVec.getLsbD_zero]
    by_cases c : i = 0 ∨ n ≤ i
    · have : x.getLsbD i = false := by
        rcases c with rfl|c
        · simp [BitVec.getLsbD,Nat.testBit_zero]
          omega
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b (Nat.pow_le_pow_right (by omega) c))
      simp [this]
    · simp
      omega

/-- A signed even displacement of `n + 1` bits. -/
def Reaches (n : Nat) (v : Int) : Prop := v % 2 = 0 ∧ -2^n ≤ v ∧ v < 2^n
instance (n v) : Decidable (Reaches n v) := inferInstanceAs (Decidable (_ ∧ _))

private theorem biased (v : BitVec 64) (n : Nat) (pos : 0 < n) (lim : n < 63) :
    ((v + (1#64 <<< n)) &&& ~~~((1#64 <<< (n+1)) - 2#64) = 0#64) ↔ Reaches n v.toInt := by
  rw [even _ _ (by omega) (by omega),Reaches]
  have p : 2^n < 2^63 := Nat.pow_lt_pow_right (by omega) lim
  have q : (2^n : Int) = ((2^n : Nat) : Int) := by simp
  have r : 2^n % 2 = 0 := by
    obtain ⟨c,rfl⟩ : ∃ c, n = c+1 := ⟨n-1,by omega⟩
    rw [pow_succ]
    omega
  rw [q,BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,pow_succ]
  have := v.isLt
  split <;> omega

theorem fits_branch_iff (value : Std.I64) (bits : Std.U32) (pos : 0 < bits.val) (lim : bits.val < 63) :
    fits_branch value bits = ok (decide (Reaches bits.val value.val)) := by
  have one : (bits.val + 1) < 64 := by omega
  have next : (⟨bits.bv + 1#32⟩ : Std.U32).val = bits.val + 1 := by
    change (bits.bv + 1#32).toNat = _
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change bits.val + 1 < _; omega)
  have two : (2#u64 : Std.U64).val ≤ (⟨1#64 <<< (bits.val + 1)⟩ : Std.U64).val := by
    change 2 ≤ (1#64 <<< (bits.val + 1)).toNat
    have a : 2^bits.val < 2^63 := Nat.pow_lt_pow_right (by omega) lim
    have b : 0 < 2^bits.val := Nat.two_pow_pos _
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,pow_succ]
    omega
  have key := biased value.bv bits.val pos lim
  have inc : bits + 1#u32 = ok ⟨bits.bv + 1#32⟩ := Straight.add _ _ (by scalar_tac)
  have low : (1#i64 : Std.I64) <<< bits = ok ⟨1#64 <<< bits.val⟩ := Straight.salBy _ _ (by change _ < 64; omega)
  have low' : Std.I64.wrapping_shl 1#i64 bits = ⟨1#64 <<< bits.val⟩ := Straight.shlI64By _ _ (by omega)
  have top : (1#u64 : Std.U64) <<< (⟨bits.bv + 1#32⟩ : Std.U32) = ok ⟨1#64 <<< (bits.val + 1)⟩ := by
    rw [Straight.shlBy _ _ (by rw [next]; exact one),next]
    rfl
  have top' : Std.U64.wrapping_shl 1#u64 ⟨bits.bv + 1#32⟩ = ⟨1#64 <<< (bits.val + 1)⟩ := by
    rw [Straight.shlU64By _ _ (by rw [next]; exact one),next]
    rfl
  have dec : (⟨1#64 <<< (bits.val + 1)⟩ : Std.U64) - 2#u64 = ok ⟨1#64 <<< (bits.val + 1) - 2#64⟩ :=
    Straight.sub _ _ two
  have inc' : Std.U32.wrapping_add bits 1#u32 = ⟨bits.bv + 1#32⟩ := rfl
  have dec' : Std.U64.wrapping_sub ⟨1#64 <<< (bits.val + 1)⟩ 2#u64 = ⟨1#64 <<< (bits.val + 1) - 2#64⟩ := rfl
  simp only [fits_branch,lift,bind_ok,low,low',inc,inc',top,top',dec,dec']
  congr 1
  rw [decide_eq_decide,UScalar.eq_equiv_bv_eq,show value.val = value.bv.toInt from rfl,← key]
  have same : (IScalar.hcast .U64 (core.num.I64.wrapping_add value ⟨1#64 <<< bits.val⟩)).bv =
      value.bv + 1#64 <<< bits.val := BitVec.signExtend_eq _
  rw [Straight.bvAnd,same]
  rfl

/-- The immediate of a B-type instruction. -/
def branchField (w : BitVec 32) : BitVec 13 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ 0#1

/-- The immediate of a J-type instruction. -/
def jumpField (w : BitVec 32) : BitVec 21 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ 0#1

/-- The immediate of a CB-type instruction. -/
def shortBranchField (w : BitVec 32) : BitVec 9 :=
  w.extractLsb' 12 1 ++ w.extractLsb' 5 2 ++ w.extractLsb' 2 1 ++ w.extractLsb' 10 2 ++ w.extractLsb' 3 2 ++ 0#1

/-- The immediate of a CJ-type instruction. -/
def shortJumpField (w : BitVec 32) : BitVec 12 :=
  w.extractLsb' 12 1 ++ w.extractLsb' 8 1 ++ w.extractLsb' 9 2 ++ w.extractLsb' 6 1 ++ w.extractLsb' 7 1 ++
    w.extractLsb' 2 1 ++ w.extractLsb' 11 1 ++ w.extractLsb' 3 3 ++ 0#1

private theorem low {v : BitVec 64} (e : v.toInt % 2 = 0) : v.getLsbD 0 = false := by
  rw [BitVec.toInt_eq_toNat_cond] at e
  simp only [BitVec.getLsbD,Nat.testBit_zero,decide_eq_false_iff_not]
  split at e <;> omega

private theorem exact {v : BitVec 64} {m : Nat} (pos : 0 < m) (lim : m ≤ 64) (lo : -2^(m-1) ≤ v.toInt)
    (hi : v.toInt < 2^(m-1)) : (v.setWidth m).toInt = v.toInt := by
  rw [← BitVec.signExtend_eq_setWidth_of_le _ lim,BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ lim]
  obtain ⟨c,rfl⟩ : ∃ c, m = c+1 := ⟨m-1,by omega⟩
  simp only [Nat.add_sub_cancel,pow_succ] at *
  apply Int.bmod_eq_of_le <;> push_cast <;> omega

theorem set_branch_field (insn : Std.U32) (v : Std.I64) (fits : Reaches 12 v.val) :
    ∃ r, set_branch insn v = ok r ∧ (branchField r.bv).toInt = v.val ∧
      r.bv &&& 0x01fff07f#32 = insn.bv &&& 0x01fff07f#32 := by
  have e := low fits.1
  refine ⟨_,by straight [set_branch],?_,?_⟩
  · rw [show v.val = v.bv.toInt from rfl,← exact (m := 13) (by omega) (by omega) fits.2.1 fits.2.2]
    congr 1
    bitwise [branchField] using e
  · bitwise using e

theorem set_jal_field (insn : Std.U32) (v : Std.I64) (fits : Reaches 20 v.val) :
    ∃ r, set_jal insn v = ok r ∧ (jumpField r.bv).toInt = v.val ∧
      r.bv &&& 0xfff#32 = insn.bv &&& 0xfff#32 := by
  have e := low fits.1
  refine ⟨_,by straight [set_jal],?_,?_⟩
  · rw [show v.val = v.bv.toInt from rfl,← exact (m := 21) (by omega) (by omega) fits.2.1 fits.2.2]
    congr 1
    bitwise [jumpField] using e
  · bitwise using e

theorem set_rvc_branch_field (insn : Std.U32) (v : Std.I64) (fits : Reaches 8 v.val) :
    ∃ r, set_rvc_branch insn v = ok r ∧ (shortBranchField r.bv).toInt = v.val ∧
      r.bv &&& 0xffffe383#32 = insn.bv &&& 0xe383#32 := by
  have e := low fits.1
  refine ⟨_,by straight [set_rvc_branch],?_,?_⟩
  · rw [show v.val = v.bv.toInt from rfl,← exact (m := 9) (by omega) (by omega) fits.2.1 fits.2.2]
    congr 1
    bitwise [shortBranchField] using e
  · bitwise using e

theorem set_rvc_jump_field (insn : Std.U32) (v : Std.I64) (fits : Reaches 11 v.val) :
    ∃ r, set_rvc_jump insn v = ok r ∧ (shortJumpField r.bv).toInt = v.val ∧
      r.bv &&& 0xffffe003#32 = insn.bv &&& 0xe003#32 := by
  have e := low fits.1
  refine ⟨_,by straight [set_rvc_jump],?_,?_⟩
  · rw [show v.val = v.bv.toInt from rfl,← exact (m := 12) (by omega) (by omega) fits.2.1 fits.2.2]
    congr 1
    bitwise [shortJumpField] using e
  · bitwise using e

/-- A displacement an `auipc` and a signed 12-bit offset can form together. -/
def Encodable (d : Int) : Prop := -2^31 - 2048 ≤ d ∧ d < 2^31 - 2048
instance (d) : Decidable (Encodable d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The offset `auipc` adds to the program counter. -/
def upper (w : BitVec 32) : BitVec 64 := (w &&& ~~~0xfff#32).signExtend 64
/-- The immediate of an I-type instruction. -/
def loadOffset (w : BitVec 32) : BitVec 64 := (w.extractLsb' 20 12).signExtend 64
/-- The immediate of an S-type instruction. -/
def storeOffset (w : BitVec 32) : BitVec 64 := (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).signExtend 64

private theorem split (d : BitVec 64) (fits : Encodable d.toInt) :
    ((d + 0x800#64).setWidth 32 &&& ~~~0xfff#32).signExtend 64 + (d.setWidth 12).signExtend 64 = d := by
  have cut : ((d + 0x800#64).setWidth 32 &&& ~~~0xfff#32).toNat
      = ((d + 0x800#64).toNat % 2^32) / 4096 * 4096 := by
    have : ∀ x : BitVec 32, (x &&& ~~~0xfff#32) = (x >>> 12) <<< 12 := by
      intro x
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp
    rw [this]
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add,BitVec.toInt_signExtend_of_le (by omega),BitVec.toInt_signExtend_of_le (by omega)]
  obtain ⟨a,b⟩ := fits
  rw [BitVec.toInt_eq_toNat_cond] at a b ⊢
  rw [cut,BitVec.toInt_eq_toNat_cond,BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat] at *
  have := d.isLt
  split at a <;> split at b <;> split <;> split <;> (rw [Int.bmod_def]; split <;> omega)

theorem pair_reaches (pc : BitVec 64) (d : Std.I64) (u j s : Std.U32) (fits : Encodable d.val) :
    ∃ hi lo store, patch_hi20 u d = ok hi ∧ patch_lo12_i j d = ok lo ∧ patch_lo12_s s d = ok store ∧
      pc + upper hi.bv + loadOffset lo.bv = pc + d.bv ∧ pc + upper hi.bv + storeOffset store.bv = pc + d.bv ∧
      hi.bv &&& 0xfff#32 = u.bv &&& 0xfff#32 ∧ lo.bv &&& 0xfffff#32 = j.bv &&& 0xfffff#32 ∧
      store.bv &&& 0x01fff07f#32 = s.bv &&& 0x01fff07f#32 := by
  have add : d + 2048#i64 = ok ⟨d.bv + 2048#64⟩ :=
    Straight.addI _ _ (by have := fits.1; scalar_tac) (by have := fits.2; scalar_tac)
  have add' : Std.I64.wrapping_add d 2048#i64 = ⟨d.bv + 2048#64⟩ := rfl
  have whole := split d.bv fits
  refine ⟨_,_,_,by straight [patch_hi20,add,add'],by straight [patch_lo12_i],by straight [patch_lo12_s],
    ?_,?_,?_,?_,?_⟩
  · rw [BitVec.add_assoc]
    refine congrArg (pc + ·) (Eq.trans (congrArg₂ (· + ·) (congrArg (BitVec.signExtend 64) ?_)
      (congrArg (BitVec.signExtend 64) ?_)) whole)
    · generalize d.bv + 2048#64 = x
      bitwise using x
    · bitwise using fits
  · rw [BitVec.add_assoc]
    refine congrArg (pc + ·) (Eq.trans (congrArg₂ (· + ·) (congrArg (BitVec.signExtend 64) ?_)
      (congrArg (BitVec.signExtend 64) ?_)) whole)
    · generalize d.bv + 2048#64 = x
      bitwise using x
    · bitwise using fits
  · bitwise using fits
  · bitwise using fits
  · bitwise using fits

/-- The displacement from a stub's `auipc` to its slot. -/
def toSlot (stubs slots : Std.U64) (i : Nat) : Int :=
  (BitVec.ofNat 64 (slots.val + 8*i) - BitVec.ofNat 64 (stubs.val + 16*i)).toInt

private theorem toSlot_eq (stubs slots : Std.U64) (i : Nat) :
    toSlot stubs slots i = Int.bmod (slots.val - stubs.val - 8*i) (2^64) := by
  rw [toSlot,BitVec.toInt_eq_toNat_bmod,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  rw [Int.bmod_def,Int.bmod_def]
  split <;> split <;> omega

private theorem encodes (x : Std.I64) :
    stubs_reach.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64Bool.call_mut () x =
      ok (decide (Encodable x.val),()) := by
  simp only [stubs_reach.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64Bool.call_mut,lift,bind_ok,
    core.convert.num.TryFromI32I64.try_from]
  have e : (core.num.I64.wrapping_add x 2048#i64).val = Int.bmod (x.val + 2048) (2^64) :=
    BitVec.toInt_add ..
  have lo := x.hmin
  have hi := x.hmax
  simp only [IScalarTy.I64_numBits_eq] at lo hi
  rw [e]
  have same : (-2^31 ≤ Int.bmod (x.val + 2048) (2^64) ∧ Int.bmod (x.val + 2048) (2^64) < 2^31) ↔
      Encodable x.val := by
    rw [Encodable,Int.bmod_def]
    split <;> omega
  split
  · rename_i c
    simp only [bind_ok,core.result.Result.is_ok,same.mp c,decide_true]
  · rename_i c
    simp only [bind_ok,core.result.Result.is_ok,mt same.mpr c,decide_false]

private theorem step (a b n : BitVec 64) : a - b - 8#64 * n.setWidth 64 =
    BitVec.ofNat 64 (a.toNat + 8*n.toNat) - BitVec.ofNat 64 (b.toNat + 16*n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub,BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem stubs_reach_iff (stubs slots count : Std.U64) (room : 16 * count.val ≤ 2^64) :
    ∃ b, stubs_reach stubs slots count = ok b ∧
      (b = true → ∀ i, i < count.val → Encodable (toSlot stubs slots i)) ∧
      (b = false → 0 < count.val →
        ¬(Encodable (toSlot stubs slots 0) ∧ Encodable (toSlot stubs slots (count.val-1)))) := by
  have cnt : (core.num.U64.saturating_sub count 1#u64).val = count.val - 1 := by
    change (BitVec.ofNat 64 (max 0 (count.val - 1))).toNat = _
    have : count.val < 2^64 := count.bv.isLt
    rw [BitVec.toNat_ofNat]
    omega
  have first : (UScalar.hcast .I64 (core.num.U64.wrapping_sub slots stubs)).val = toSlot stubs slots 0 := by
    change (BitVec.setWidth 64 (slots.bv - stubs.bv)).toInt = _
    rw [BitVec.setWidth_eq,toSlot]
    congr 2 <;> simp
  have last : (core.num.I64.wrapping_sub (UScalar.hcast .I64 (core.num.U64.wrapping_sub slots stubs))
      (core.num.I64.wrapping_mul 8#i64 (UScalar.hcast .I64 (core.num.U64.saturating_sub count 1#u64)))).val
        = toSlot stubs slots (count.val - 1) := by
    rw [← cnt]
    generalize core.num.U64.saturating_sub count 1#u64 = n
    change (BitVec.setWidth 64 (slots.bv - stubs.bv) - 8#64 * BitVec.setWidth 64 n.bv).toInt = _
    rw [BitVec.setWidth_eq,toSlot]
    exact congrArg BitVec.toInt (step slots.bv stubs.bv n.bv)
  simp only [stubs_reach,lift,bind_ok,core.slice.Slice.iter,
    core.slice.iter.IteratorSliceIter.all_eq
      stubs_reach.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64Bool () (fun x : Std.I64 => decide (Encodable x.val)) encodes]
  refine ⟨_,rfl,?_,?_⟩
  · intro both i lt
    simp [Array.make,Array.to_slice,first,last] at both
    obtain ⟨⟨a,b⟩,c,d⟩ := both
    rw [toSlot_eq] at *
    rw [Encodable]
    rw [Int.bmod_def] at *
    split at a <;> split at c <;> split <;> omega
  · intro miss _ both
    simp [Array.make,Array.to_slice,first,last,both] at miss

#print axioms fits_branch_iff
#print axioms set_branch_field
#print axioms set_jal_field
#print axioms set_rvc_branch_field
#print axioms set_rvc_jump_field
#print axioms pair_reaches
#print axioms stubs_reach_iff

end RiscvBranch
