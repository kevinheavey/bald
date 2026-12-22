import Straight
import IncrementalSlots
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Capacity reserved for sections that may grow in a later link. -/
open Aeneas Aeneas.Std Result bald_incremental_slots
namespace SlotRung
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- `checked_incremental_slot` on natural numbers. -/
def slot (size : Nat) : Option Nat :=
  if size = 0 then some 0 else if size > 2^63 - 32 then none else
  let need := size + size/2 + 48
  let base := 2^(Nat.log 2 (need-1))
  some (if need ≤ base + base/2 then base + base/2 else base*2)
/-- A power of two or three times one, and at least 64. -/
def Rung (r : Nat) := ∃ k, 5 ≤ k ∧ (r = 2^(k+1) ∨ r = 3 * 2^k)

private theorem rung (size : Nat) (h : 0 < size) (lim : size ≤ 2^63-32) : ∃ r, slot size = some r ∧ Rung r ∧
    size + size/2 + 48 ≤ r ∧ r ≤ 3*2^62 ∧ ∀ q, Rung q → size + size/2 + 48 ≤ q → r ≤ q := by
  obtain ⟨k,hk⟩ : ∃ k, Nat.log 2 (size + size/2 + 48-1) = k := ⟨_,rfl⟩
  have lo : 2^k ≤ size + size/2 + 48-1 := hk ▸ Nat.pow_log_le_self 2 (by omega)
  have hi : size + size/2 + 48-1 < 2^(k+1) := hk ▸ Nat.lt_pow_succ_log_self (by omega) _
  have k0 : 5 ≤ k := by by_contra! c; have := Nat.pow_le_pow_right (n:=2) (by omega) (show k+1 ≤ 5 by omega); omega
  have k1 : k ≤ 63 := by by_contra! c; have := Nat.pow_le_pow_right (n:=2) (by omega) (show 64 ≤ k by omega); omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have e : slot size = some (if size + size/2 + 48 ≤ 3*2^j then 3*2^j else 2^(j+2)) := by
    have z : 2^63-32 = 9223372036854775776 := by decide
    rw [slot,ite_eq_right (by omega),ite_eq_right (by omega)]
    simp only [hk,pow_succ]
    generalize 2^j = p
    congr 1; split <;> split <;> omega
  have top : j + 1 = 63 → size + size/2 + 48 ≤ 3*2^j := by intro h; obtain rfl : j = 62 := by omega
                                                           omega
  refine ⟨_,e,?_,?_,?_,?_⟩
  · split
    · exact ⟨j,by
        by_contra! c
        have : j = 4 := by omega
        subst this; omega, .inr rfl⟩
    · exact ⟨j+1,k0,.inl rfl⟩
  · split <;> simp only [pow_succ] at * <;> omega
  · have := Nat.pow_le_pow_right (n:=2) (by omega) (show j ≤ 62 by omega)
    split
    · omega
    · have := Nat.pow_le_pow_right (n:=2) (by omega) (show j+2 ≤ 63 by omega)
      omega
  · rintro q ⟨i,_,hq⟩ g
    have mono := fun a b => Nat.pow_le_pow_right (n:=2) (by omega) (i:=a) (j:=b)
    simp only [pow_succ] at *
    rcases Nat.lt_trichotomy i j with c | rfl | c
    · have := mono (i+1) j c
      simp only [pow_succ] at this
      rcases hq with rfl | rfl <;> omega
    · rcases hq with rfl | rfl <;> split <;> omega
    · have := mono (j+1) i c
      simp only [pow_succ] at this
      rcases hq with rfl | rfl <;> split <;> omega

private theorem slot_eq (size : Std.U64) :
    ∃ r, checked_incremental_slot size = ok r ∧ r.map UScalar.val = slot size.val := by
  have max : Std.U64.max = 2^64 - 1 := by scalar_tac
  rw [checked_incremental_slot]
  by_cases zero : size.val = 0
  · have : size = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
    subst this
    exact ⟨some 0#u64,by simp,by simp [slot]⟩
  have : ¬ size = 0#u64 := by intro h; exact zero (by simp [h])
  rw [ite_eq_right this]
  have limit : (1#u64 : Std.U64) <<< 63#i32 = ok 9223372036854775808#u64 := Straight.shl _ _ (by decide)
  have limit' : Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 63#i32) = 9223372036854775808#u64 :=
    Straight.shlU64 _ _ (by decide)
  obtain ⟨top,a,a',tv⟩ := Straight.minus64 9223372036854775808#u64 32#u64 (by simp)
  have tv : top.val = 2^63 - 32 := by simpa using tv
  simp only [limit,limit',a,a',lift,bind_ok]
  by_cases big : size.val > 2^63 - 32
  · rw [ite_eq_left (show size > top by scalar_tac)]
    exact ⟨none,rfl,by rw [slot,ite_eq_right zero,ite_eq_left big]; rfl⟩
  rw [ite_eq_right (show ¬ size > top by scalar_tac)]
  obtain ⟨half,b,hv⟩ := Straight.result (Std.U64.div_spec size (y := 2#u64) (by simp))
  have hv : half.val = size.val/2 := by simpa using hv
  obtain ⟨x,c,c',xv⟩ := Straight.plus64 size half (by omega)
  obtain ⟨need,d,d',nv⟩ := Straight.plus64 x 48#u64 (by simp; omega)
  obtain ⟨y,e,e',yv⟩ := Straight.minus64 need 1#u64 (by simp at *; omega)
  have nv : need.val = size.val + size.val/2 + 48 := by simp at nv; omega
  have yv : y.val = size.val + size.val/2 + 48 - 1 := by simp at yv; omega
  obtain ⟨k,f,kv⟩ := Straight.result (UScalar.ilog2.spec y (by omega))
  rw [Nat.log2_eq_log_two] at kv
  have low : 2^k.val ≤ y.val := by rw [kv]; exact Nat.pow_log_le_self 2 (by omega)
  have k63 : k.val < 64 := by rw [kv]; exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  have five : 5 ≤ k.val := by rw [kv]; exact Nat.le_log_of_pow_le (by omega) (by omega)
  have even := Nat.pow_dvd_pow 2 five
  have bv : (⟨1#64 <<< k.val⟩ : Std.U64).val = 2^k.val := by
    change (1#64 <<< k.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    have : 2^k.val < 2^64 := Nat.pow_lt_pow_right (by omega) k63
    omega
  have g : (1#u64 : Std.U64) <<< k = ok ⟨1#64 <<< k.val⟩ := Straight.shlBy _ _ k63
  have g' : Std.U64.wrapping_shl 1#u64 k = ⟨1#64 <<< k.val⟩ := Straight.shlU64By _ _ k63
  generalize (⟨1#64 <<< k.val⟩ : Std.U64) = base at *
  obtain ⟨mid,i,mv⟩ := Straight.result (Std.U64.div_spec base (y := 2#u64) (by simp))
  have mv : mid.val = base.val/2 := by simpa using mv
  have cap : base.val ≤ 2^63 := by rw [bv]; exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨rung,j,j',rv⟩ := Straight.plus64 base mid (by omega)
  have want : slot size.val = some (if need.val ≤ rung.val then rung.val else base.val * 2) := by
    rw [slot,ite_eq_right zero,ite_eq_right big]
    simp only [← yv,← kv,← bv,nv,rv,mv]
  have f : core.num.U64.ilog2 y = ok k := f
  simp only [b,c,c',d,d',e,e',f,g,g',i,j,j',lift,bind_ok]
  by_cases fits : need.val ≤ rung.val
  · rw [ite_eq_left (show need ≤ rung by scalar_tac)]
    exact ⟨_,rfl,by rw [want,ite_eq_left fits]; rfl⟩
  · rw [ite_eq_right (show ¬ need ≤ rung by scalar_tac)]
    have less : base.val < 2^63 := by omega
    obtain ⟨twice,l,l',lv⟩ := Straight.times64 base 2#u64 (by simp; omega)
    refine ⟨some twice,by simp only [l,l',bind_ok],?_⟩
    rw [want,ite_eq_right fits]
    simpa using lv

/-- Room for half as much again and 48 bytes. -/
def Needs (size q : Nat) : Prop := size + size/2 + 48 ≤ q

theorem smallest_fitting_rung (size : Std.U64) :
    ∃ r, checked_incremental_slot size = ok r ∧
      match r with
      | none => ∀ q, Rung q → Needs size.val q → 2^64 ≤ q
      | some r => if size.val = 0 then r.val = 0 else
          Rung r.val ∧ Needs size.val r.val ∧ ∀ q, Rung q → Needs size.val q → r.val ≤ q := by
  obtain ⟨r,run,eq⟩ := slot_eq size
  refine ⟨r,run,?_⟩
  by_cases zero : size.val = 0
  · rw [slot,ite_eq_left zero] at eq
    cases r with
    | none => simp at eq
    | some r => simpa [zero] using eq
  by_cases big : size.val ≤ 2^63-32
  · obtain ⟨q,same,isRung,fits,_,least⟩ := rung size.val (by omega) big
    rw [same] at eq
    cases r with
    | none => simp at eq
    | some r =>
      have : r.val = q := by simpa using eq
      simp only [zero,ite_false,this]
      exact ⟨isRung,fits,least⟩
  · rw [slot,ite_eq_right zero,ite_eq_left (by omega)] at eq
    cases r with
    | some r => simp at eq
    | none =>
      rintro q ⟨k,_,h⟩ need
      unfold Needs at need
      have top : 3 * 2^62 < q := by omega
      by_contra! c
      rcases h with rfl|rfl
      · have : k + 1 < 64 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp c
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show k+1 ≤ 63 by omega)
        omega
      · by_cases s : k ≤ 62
        · have := Nat.pow_le_pow_right (n := 2) (by omega) s
          omega
        · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 63 ≤ k by omega)
          omega

/-- The headroom of the levels below the ladder: `size/d + pad`, on 16 bytes. -/
def tighter (d pad size : Nat) : Option Nat :=
  if size = 0 then some 0 else
  let slot := (size + size/d + pad + 15)/16*16
  if slot < 2^64 then some slot else none

private theorem align (x : Std.U64) : (x &&& ~~~15#u64).val = x.val/16*16 := by
  change (x.bv &&& ~~~15#64).toNat = _
  have : x.bv &&& ~~~15#64 = (x.bv >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  rw [this]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have : x.bv.toNat < 2^64 := x.bv.isLt
  change x.val / 2^4 * 2^4 % 2^64 = _
  change x.val < _ at this
  omega

private theorem room (size : Std.U64) (part pad : Std.U64) (d p : Nat) (zero : size.val ≠ 0) (two : 2 ≤ d)
    (pv : part.val = size.val/d) (qv : pad.val = p) (small : p ≤ 12) :
    ∃ a extra, part + pad = ok a ∧ Std.U64.wrapping_add part pad = a ∧ a + 15#u64 = ok extra ∧
      Std.U64.wrapping_add a 15#u64 = extra ∧
      (match Std.U64.checked_add size extra with
        | some v => (some (v &&& ~~~15#u64)).map UScalar.val
        | none => none) = tighter d p size.val := by
  have bound := size.bv.isLt
  change size.val < 2^64 at bound
  have half : size.val/d ≤ size.val/2 := Nat.div_le_div_left two (by omega)
  have max : Std.U64.max = 2^64 - 1 := by scalar_tac
  obtain ⟨a,run,run',av⟩ := Straight.plus64 part pad (by omega)
  obtain ⟨extra,more,more',ev⟩ := Straight.plus64 a 15#u64 (by simp; omega)
  have ev : extra.val = size.val/d + p + 15 := by simp at ev; omega
  refine ⟨a,extra,run,run',more,more',?_⟩
  have spec := Std.U64.checked_add_bv_spec size extra
  rw [tighter,ite_eq_right zero]
  split at spec
  · rename_i v same
    rw [same]
    simp only [Option.map_some,align]
    rw [ite_eq_left (by omega),show v.val = size.val + size.val/d + p + 15 by omega]
  · rename_i same
    rw [same]
    simp only
    rw [ite_eq_right (by omega)]

private theorem down (x : Std.U64) (s : Std.U8) (h : s.val < 64) : ∃ z, x >>> s = ok z ∧
    Std.U64.wrapping_shr x (UScalar.cast .U32 s) = z ∧ z.val = x.val / 2^s.val := by
  refine ⟨⟨x.bv >>> s.val⟩,?_,?_,?_⟩
  · change UScalar.shiftRight x s.val = _
    simp only [UScalar.shiftRight,show s.val < UScalarTy.U64.numBits from h,ite_true]
    rfl
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight ?_)
    change (s.bv.setWidth 32).toNat % 64 = s.val
    rw [BitVec.toNat_setWidth]
    change s.val % 2^32 % 64 = s.val
    omega
  · change (x.bv >>> s.val).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

/-- The body the three levels share, with shift counts `s` and `t`. -/
private theorem body (size : Std.U64) (zero : size.val ≠ 0) (s t : Std.U8) (d p : Nat) (small : s.val < 64)
    (small' : t.val < 64) (two : 2 ≤ d) (hd : 2^s.val = d) (hp : 48 / 2^t.val = p) (less : p ≤ 12) :
    ∃ part pad a extra, size >>> s = ok part ∧ Std.U64.wrapping_shr size (UScalar.cast .U32 s) = part ∧
      (48#u64 : Std.U64) >>> t = ok pad ∧ Std.U64.wrapping_shr 48#u64 (UScalar.cast .U32 t) = pad ∧
      part + pad = ok a ∧ Std.U64.wrapping_add part pad = a ∧ a + 15#u64 = ok extra ∧
      Std.U64.wrapping_add a 15#u64 = extra ∧
      (match Std.U64.checked_add size extra with
        | some v => (some (v &&& ~~~15#u64)).map UScalar.val
        | none => none) = tighter d p size.val := by
  obtain ⟨part,a,a',pv⟩ := down size s small
  obtain ⟨pad,b,b',qv⟩ := down 48#u64 t small'
  obtain ⟨c,extra,rest⟩ := room size part pad d p zero two (by rw [pv,hd]) (by rw [qv,← hp]; rfl) less
  exact ⟨part,pad,c,extra,a,a',b,b',rest⟩

theorem tighter_levels_align (size : Std.U64) (level : CodeLevel) :
    ∃ r, checked_code_slot size level = ok r ∧
      match level with
      | .Ladder => checked_incremental_slot size = ok r
      | .Quarter => r.map UScalar.val = tighter 4 12 size.val
      | .Eighth => r.map UScalar.val = tighter 8 3 size.val
      | .Sixteenth => r.map UScalar.val = tighter 16 0 size.val := by
  by_cases zero : size.val = 0
  · have : size = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
    subst this
    cases level <;> exact ⟨some 0#u64,by simp [checked_code_slot,checked_incremental_slot],by simp [tighter,checked_incremental_slot]⟩
  have nz : ¬ size = 0#u64 := by intro h; exact zero (by simp [h])
  cases level with
  | Ladder =>
    obtain ⟨r,run,_⟩ := slot_eq size
    exact ⟨r,run,run⟩
  | Quarter =>
    obtain ⟨part,pad,a,extra,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := body size zero 2#u8 2#u8 4 12 (by decide) (by decide)
      (by omega) rfl rfl (by omega)
    have n1 : (1#u8 : Std.U8) + 1#u8 = ok 2#u8 := Straight.add _ _ (by scalar_tac)
    have n2 : (2#u8 : Std.U8) * 1#u8 = ok 2#u8 := Straight.mul _ _ (by scalar_tac)
    have n3 : Std.U8.wrapping_add 1#u8 1#u8 = 2#u8 := rfl
    have n4 : Std.U8.wrapping_mul 2#u8 1#u8 = 2#u8 := rfl
    have n5 : UScalar.cast .U8 1#u8 = 1#u8 := rfl
    simp only [checked_code_slot,nz,ite_false,lift,bind_ok,n1,n2,n3,n4,n5,h1,h2,h3,h4,h5,h6,h7,h8]
    rw [← h9]
    cases Std.U64.checked_add size extra with
    | none => exact ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok],rfl⟩
    | some v => exact ⟨some (v &&& ~~~15#u64),by simp only [core.option.Try.branch,bind_ok],rfl⟩
  | Eighth =>
    obtain ⟨part,pad,a,extra,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := body size zero 3#u8 4#u8 8 3 (by decide) (by decide)
      (by omega) rfl rfl (by omega)
    have n1 : (2#u8 : Std.U8) + 1#u8 = ok 3#u8 := Straight.add _ _ (by scalar_tac)
    have n2 : (2#u8 : Std.U8) * 2#u8 = ok 4#u8 := Straight.mul _ _ (by scalar_tac)
    have n3 : Std.U8.wrapping_add 2#u8 1#u8 = 3#u8 := rfl
    have n4 : Std.U8.wrapping_mul 2#u8 2#u8 = 4#u8 := rfl
    have n5 : UScalar.cast .U8 2#u8 = 2#u8 := rfl
    simp only [checked_code_slot,nz,ite_false,lift,bind_ok,n1,n2,n3,n4,n5,h1,h2,h3,h4,h5,h6,h7,h8]
    rw [← h9]
    cases Std.U64.checked_add size extra with
    | none => exact ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok],rfl⟩
    | some v => exact ⟨some (v &&& ~~~15#u64),by simp only [core.option.Try.branch,bind_ok],rfl⟩
  | Sixteenth =>
    obtain ⟨part,pad,a,extra,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := body size zero 4#u8 6#u8 16 0 (by decide) (by decide)
      (by omega) rfl rfl (by omega)
    have n1 : (3#u8 : Std.U8) + 1#u8 = ok 4#u8 := Straight.add _ _ (by scalar_tac)
    have n2 : (2#u8 : Std.U8) * 3#u8 = ok 6#u8 := Straight.mul _ _ (by scalar_tac)
    have n3 : Std.U8.wrapping_add 3#u8 1#u8 = 4#u8 := rfl
    have n4 : Std.U8.wrapping_mul 2#u8 3#u8 = 6#u8 := rfl
    have n5 : UScalar.cast .U8 3#u8 = 3#u8 := rfl
    simp only [checked_code_slot,nz,ite_false,lift,bind_ok,n1,n2,n3,n4,n5,h1,h2,h3,h4,h5,h6,h7,h8]
    rw [← h9]
    cases Std.U64.checked_add size extra with
    | none => exact ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok],rfl⟩
    | some v => exact ⟨some (v &&& ~~~15#u64),by simp only [core.option.Try.branch,bind_ok],rfl⟩

#print axioms smallest_fitting_rung
#print axioms tighter_levels_align

end SlotRung
