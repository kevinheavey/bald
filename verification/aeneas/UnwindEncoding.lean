import MachoLinkRuntimeUnwind
import MachoLinkTablesUnwind
import UnwindFinish

/-! The bits of an encoding that Bald sets are the ones that the reference
reads, and it keeps the compiler's others. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open MachoLink (Unwind)
open MachoLink.Tables.Unwinding (Stored hasLsda load codeWidths)
open MachoLink.Runtime (mode)
open UnwindFinish (step_eq)
namespace UnwindEncoding

set_option linter.unusedSimpArgs false

theorem startBit : bald_macho_types.UNWIND_IS_NOT_FUNCTION_START = 2147483648#u32 := by
  simp [bald_macho_types.UNWIND_IS_NOT_FUNCTION_START]
theorem lsdaBit : bald_macho_types.UNWIND_HAS_LSDA = 1073741824#u32 := by simp [bald_macho_types.UNWIND_HAS_LSDA]
theorem personalityBits : bald_macho_types.UNWIND_PERSONALITY_MASK = 805306368#u32 := by
  simp [bald_macho_types.UNWIND_PERSONALITY_MASK]
theorem personalityShift : bald_macho_types.UNWIND_PERSONALITY_SHIFT = 28#u32 := by
  simp [bald_macho_types.UNWIND_PERSONALITY_SHIFT]
theorem offsetBits : bald_macho_types.UNWIND_DWARF_OFFSET_MASK = 16777215#u32 := by
  simp [bald_macho_types.UNWIND_DWARF_OFFSET_MASK]

theorem shlBy28 (x : Std.U32) : Std.U32.wrapping_shl x 28#u32 = ⟨x.bv <<< (28 : Nat)⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr rfl

theorem low28 (e : Std.U32) : (e &&& 268435455#u32).val = e.val % 2^28 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod e.val 28

/-- The encoding's fields, for a personality's number up to three. -/
theorem rules_value : RULES = 268435455#u32 := by
  unfold RULES
  rw [startBit,lsdaBit,personalityBits]
  exact UScalar.eq_of_val_eq (by decide)

theorem linked_value (e p : Std.U32) (lsda : Bool) (three : p.val ≤ 3) : ∃ r, linked e p lsda = ok r ∧
    r.val = e.val % 2^28 + 2^28 * p.val + 2^30 * lsda.toNat := by
  have shift : p <<< 28#u32 = ok ⟨p.bv <<< (28 : Nat)⟩ := Straight.shlBy p 28#u32 (by decide)
  let s : Std.U32 := ⟨p.bv <<< (28 : Nat)⟩
  have iss : s.val = 2^28 * p.val := by
    change BitVec.toNat _ = _
    rw [BitVec.toNat_shiftLeft]
    change (p.val <<< 28) % 2^32 = _
    rw [Nat.shiftLeft_eq]; omega
  have low : (e &&& 268435455#u32).val < 2^28 := by rw [low28]; omega
  have two : ((e &&& 268435455#u32) ||| s).val = e.val % 2^28 + 2^28 * p.val := by
    rw [UScalar.val_or,iss,low28,Nat.lor_comm,← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  let b : Std.U32 := if lsda then 1073741824#u32 else 0#u32
  have isb : b.val = 2^30 * lsda.toNat := by cases lsda <;> rfl
  have three' : ((e &&& 268435455#u32) ||| s ||| b).val = e.val % 2^28 + 2^28 * p.val + 2^30 * lsda.toNat := by
    rw [UScalar.val_or,two,isb,Nat.lor_comm,← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  refine ⟨_,?_,three'⟩
  have choice : (if lsda then ok 1073741824#u32 else ok 0#u32) = ok b := by cases lsda <;> rfl
  simp only [linked,rules_value,lsdaBit,personalityShift,lift,step_eq,bind_ok,choice,shift,shlBy28]
  rfl

theorem fields {r low p b : Nat} (l : low < 2^28) (three : p ≤ 3) (one : b ≤ 1) (is : r = low + 2^28 * p + 2^30 * b) :
    MachoLink.Tables.unpack codeWidths r = [low,p,b,0] := by
  subst is
  simp only [codeWidths,MachoLink.Tables.unpack,List.cons.injEq,and_true]
  omega

/-- The reference reader sees the compiler's encoding, the personality with
the given number and the LSDA. -/
theorem linked_loads (e p : Std.U32) (lsda : Option Nat) (three : p.val ≤ 3) (base start : Nat) (names : List Nat)
    (known : p.val ≤ names.length) : ∃ r, linked e p lsda.isSome = ok r ∧ hasLsda r.val = lsda.isSome ∧
      load base names ⟨start,r.val,lsda⟩ = .ok ⟨base+start,e.val % 2^28,
        if p.val = 0 then none else names[p.val-1]?,lsda.map (base+·)⟩ := by
  obtain ⟨r,run,is⟩ := linked_value e p lsda.isSome three
  have parts := fields (by omega) three (Bool.toNat_le _) is
  refine ⟨r,run,?_,?_⟩
  · rw [hasLsda,parts]; cases lsda <;> rfl
  · simp only [load,parts]
    by_cases none : p.val = 0
    · simp [none]
    · have here : p.val - 1 < names.length := by omega
      simp [none,here]

/-- A row that defers to `__eh_frame` stays one, for the same personality
and LSDA. The unwinder starts at the given record if its offset fits, and
otherwise reads them all. -/
theorem deferred_finds (e o : Std.U32) : ∃ r, deferred e o = ok r ∧ r.val / 2^24 = e.val / 2^24 ∧
    r.val % 2^24 = (if o.val < 2^24 then o.val else 0) ∧ mode r.val = mode e.val ∧ ∀ records pc, MachoLink.Runtime.Frames.lookup records (r.val % 2^24) pc =
      if o.val < 2^24 then MachoLink.Runtime.Frames.lookup records o.val pc
      else MachoLink.Runtime.Frames.scan records pc := by
  have mask : ~~~ (16777215#u32 : Std.U32) = 4278190080#u32 := UScalar.eq_of_val_eq (by decide)
  have high : (e &&& 4278190080#u32).val = 2^24 * (e.val / 2^24) := by
    have small : e.val < 2^32 := e.hBounds
    rw [UScalar.val_and]
    change e.val &&& (2^32 - 2^24) = _
    have := Nat.and_two_pow_sub_one_eq_mod (e.val / 2^24) 8
    rw [show (2^32 - 2^24 : Nat) = 2^24 * (2^8 - 1) by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_mul,Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow]
    by_cases low : 24 ≤ i
    · rw [show i-24+24 = i by omega]
      by_cases top : i < 32
      · simp [low]; omega
      · have : e.val.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · simp [low]
  let h : Std.U32 := if o.val < 2^24 then o else 0#u32
  have small : h.val < 2^24 := by
    simp only [h]; split
    · assumption
    · decide
  have hint : dwarf_offset_hint o = ok h := by
    simp only [dwarf_offset_hint,offsetBits]
    by_cases fits : o.val < 2^24
    · have : o ≤ 16777215#u32 := by change o.val ≤ 16777215; omega
      simp only [this,ite_true,h,fits]
    · have : ¬ o ≤ 16777215#u32 := by change ¬ o.val ≤ 16777215; omega
      simp only [this,ite_false,h,fits]
  have value : ((e &&& 4278190080#u32) ||| h).val = 2^24 * (e.val / 2^24) + h.val := by
    rw [UScalar.val_or,high,← Nat.two_pow_add_eq_or_of_lt small]
  have low : h.val = if o.val < 2^24 then o.val else 0 := by simp only [h]; split <;> rfl
  refine ⟨(e &&& 4278190080#u32) ||| h,?_,by omega,by rw [← low]; omega,?_,?_⟩
  · simp only [deferred,offsetBits,lift,step_eq,bind_ok,mask,hint]
  · simp only [mode]; omega
  · intro records pc
    rw [show ((e &&& 4278190080#u32) ||| h).val % 2^24 = h.val by omega]
    by_cases fits : o.val < 2^24
    · simp only [h,fits,ite_true]
    · simp only [h,fits,ite_false]; rfl

#print axioms linked_loads
#print axioms deferred_finds

end UnwindEncoding
