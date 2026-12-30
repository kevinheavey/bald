import Straight
import LoopInverse
import MachoSectionMerge

/-! An atom of an incremental image gets at least its own size as room. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
namespace MachoSlotRoom
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem half (x d : Std.U64) (pos : 0 < d.val) : ∃ h, x / d = ok h ∧ h.val = x.val/d.val := by
  obtain ⟨h,run,h_⟩ := Straight.result (Std.U64.div_spec x (y := d) (by omega))
  exact ⟨h,run,by simpa using h_⟩

theorem ladder {size : Std.U64} (small : size.val < 2^50) {o} (run : bald_incremental_slots.checked_incremental_slot size = ok o) : ∀ r, o = some r → size.val ≤ r.val := by
  unfold bald_incremental_slots.checked_incremental_slot at run
  have max : Std.U64.max = 2^64 - 1 := by scalar_tac
  split at run
  · rename_i zero
    subst zero
    intro r _; exact Nat.zero_le _
  rename_i zero
  have some_ : 0 < size.val := by
    rcases Nat.eq_zero_or_pos size.val with h | h
    · exact absurd (UScalar.eq_of_val_eq h) zero
    · exact h
  have limit : (1#u64 : Std.U64) <<< 63#i32 = ok 9223372036854775808#u64 := Straight.shl _ _ (by decide)
  have limit' : Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 63#i32) = 9223372036854775808#u64 := Straight.shlU64 _ _ (by decide)
  obtain ⟨top,a,a',top_⟩ := Straight.minus64 9223372036854775808#u64 32#u64 (by simp)
  have top_ : top.val = 2^63 - 32 := by simpa using top_
  obtain ⟨h,b,h_⟩ := half size 2#u64 (by decide)
  have h_ : h.val = size.val/2 := h_
  obtain ⟨x,c,c',x_⟩ := Straight.plus64 size h (by omega)
  obtain ⟨need,d,d',need_⟩ := Straight.plus64 x 48#u64 (by change x.val+48 ≤ _; omega)
  have need_ : need.val = x.val+48 := need_
  obtain ⟨y,e,e',y_⟩ := Straight.minus64 need 1#u64 (by change 1 ≤ need.val; omega)
  have y_ : y.val = need.val-1 := y_
  obtain ⟨k,f,k_⟩ := Straight.result (UScalar.ilog2.spec y (by omega))
  have f : core.num.U64.ilog2 y = ok k := f
  have low : 2^k.val ≤ y.val := by rw [k_]; exact Nat.log2_self_le (by omega)
  have high : y.val < 2^(k.val+1) := by rw [k_]; exact Nat.lt_log2_self
  have k_ : k.val < 52 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt low (by omega))
  have g : (1#u64 : Std.U64) <<< k = ok ⟨1#64 <<< k.val⟩ := Straight.shlBy _ _ (by show k.val < 64; omega)
  have g' : Std.U64.wrapping_shl 1#u64 k = ⟨1#64 <<< k.val⟩ := Straight.shlU64By _ _ (by omega)
  have cap : 2^k.val < 2^52 := Nat.pow_lt_pow_right (by decide) k_
  have base_ : (⟨1#64 <<< k.val⟩ : Std.U64).val = 2^k.val := by
    change (1#64 <<< k.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  generalize (⟨1#64 <<< k.val⟩ : Std.U64) = base at *
  obtain ⟨mid,i,mid_⟩ := half base 2#u64 (by decide)
  have mid_ : mid.val = base.val/2 := mid_
  obtain ⟨rung,j,j',rung_⟩ := Straight.plus64 base mid (by omega)
  obtain ⟨twice,l,l',twice_⟩ := Straight.times64 base 2#u64 (by change base.val*2 ≤ _; omega)
  have twice_ : twice.val = base.val*2 := twice_
  simp only [limit,limit',a,a',b,c,c',d,d',e,e',f,g,g',i,j,j',l,l',lift,bind_ok] at run
  rw [Nat.pow_succ] at high
  split at run
  · intro r o_; rw [← got run] at o_; simp at o_
  split at run
  · rename_i fits
    have fits : need.val ≤ rung.val := fits
    intro r o_; rw [← got run] at o_; obtain rfl := Option.some.inj o_; omega
  · intro r o_; rw [← got run] at o_; obtain rfl := Option.some.inj o_; omega

/-- The other levels round up to 16 bytes. -/
theorem rounded {size extra v : Std.U64} (more : 15 ≤ extra.val) (sum : v.val = size.val+extra.val) : size.val ≤ (v &&& ~~~ 15#u64).val := by
  have low : (v &&& ~~~ 15#u64).val = v.val/16*16 := by
    change (v.bv &&& ~~~15#64).toNat = _
    have : v.bv &&& ~~~15#64 = (v.bv >>> 4) <<< 4 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp
    rw [this]
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    have : v.bv.toNat < 2^64 := v.bv.isLt
    change v.val / 2^4 * 2^4 % 2^64 = _
    change v.val < _ at this
    omega
  omega

theorem down (x : Std.U64) (s : Std.U8) (h : s.val < 64) : ∃ z, x >>> s = ok z ∧ Std.U64.wrapping_shr x (UScalar.cast .U32 s) = z ∧ z.val ≤ x.val := by
  refine ⟨⟨x.bv >>> s.val⟩,?_,?_,?_⟩
  · change UScalar.shiftRight x s.val = _
    simp only [UScalar.shiftRight,show s.val < UScalarTy.U64.numBits from h,ite_true]
    rfl
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight ?_)
    change (s.bv.setWidth 32).toNat % 64 = s.val
    rw [BitVec.toNat_setWidth]
    change s.val % 2^32 % 64 = s.val
    omega
  · change (x.bv >>> s.val).toNat ≤ x.bv.toNat
    rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_le ..

/-- What the three levels share, with shift counts `s` and `t`. -/
theorem shared {size : Std.U64} (small : size.val < 2^50) (s t : Std.U8) (hs : s.val < 64) (ht : t.val < 64) :
    ∃ part pad a extra, size >>> s = ok part ∧ Std.U64.wrapping_shr size (UScalar.cast .U32 s) = part ∧ (48#u64 : Std.U64) >>> t = ok pad ∧
      Std.U64.wrapping_shr 48#u64 (UScalar.cast .U32 t) = pad ∧ part + pad = ok a ∧ Std.U64.wrapping_add part pad = a ∧ a + 15#u64 = ok extra ∧
      Std.U64.wrapping_add a 15#u64 = extra ∧ ∀ v, U64.checked_add size extra = some v → size.val ≤ (v &&& ~~~ 15#u64).val := by
  have max : Std.U64.max = 2^64 - 1 := by scalar_tac
  obtain ⟨part,a,a',part_⟩ := down size s hs
  obtain ⟨pad,b,b',pad_⟩ := down 48#u64 t ht
  have pad_ : pad.val ≤ 48 := pad_
  obtain ⟨c,d,d',c_⟩ := Straight.plus64 part pad (by omega)
  obtain ⟨e,f,f',e_⟩ := Straight.plus64 c 15#u64 (by change c.val+15 ≤ _; omega)
  have e_ : e.val = c.val+15 := e_
  refine ⟨part,pad,c,e,a,a',b,b',d,d',f,f',fun v v_ => ?_⟩
  have spec := Std.U64.checked_add_bv_spec size e
  rw [v_] at spec
  exact rounded (by omega) spec.2.1

theorem level {size : Std.U64} (small : size.val < 2^50) {c o} (run : bald_incremental_slots.checked_code_slot size c = ok o) : ∀ r, o = some r → size.val ≤ r.val := by
  unfold bald_incremental_slots.checked_code_slot at run
  cases c with
  | Ladder => exact ladder small run
  | Quarter =>
    simp only at run
    split at run
    · rename_i zero
      subst zero
      intro r _; exact Nat.zero_le _
    obtain ⟨part,pad,a,extra,e1,e2,e3,e4,e5,e6,e7,e8,fine⟩ := shared small 2#u8 2#u8 (by decide) (by decide)
    have n1 : UScalar.cast .U8 1#u8 = 1#u8 := rfl
    have n2 : (1#u8 : Std.U8) + 1#u8 = ok 2#u8 := by rfl
    have n3 : Std.U8.wrapping_add 1#u8 1#u8 = 2#u8 := by rfl
    have n4 : (2#u8 : Std.U8) * 1#u8 = ok 2#u8 := by rfl
    have n5 : Std.U8.wrapping_mul 2#u8 1#u8 = 2#u8 := by rfl
    simp only [n1,n2,n3,n4,n5,e1,e2,e3,e4,e5,e6,e7,e8,lift,bind_ok] at run
    intro r o_
    subst o_
    cases sum : U64.checked_add size extra with
    | none => simp [sum,core.option.Try.branch,core.option.FromResidual.from_residual] at run
    | some v =>
      simp only [sum,bind_ok,core.option.Try.branch] at run
      rw [← Option.some.inj (got run)]
      exact fine v sum
  | Eighth =>
    simp only at run
    split at run
    · rename_i zero
      subst zero
      intro r _; exact Nat.zero_le _
    obtain ⟨part,pad,a,extra,e1,e2,e3,e4,e5,e6,e7,e8,fine⟩ := shared small 3#u8 4#u8 (by decide) (by decide)
    have n1 : UScalar.cast .U8 2#u8 = 2#u8 := rfl
    have n2 : (2#u8 : Std.U8) + 1#u8 = ok 3#u8 := by rfl
    have n3 : Std.U8.wrapping_add 2#u8 1#u8 = 3#u8 := by rfl
    have n4 : (2#u8 : Std.U8) * 2#u8 = ok 4#u8 := by rfl
    have n5 : Std.U8.wrapping_mul 2#u8 2#u8 = 4#u8 := by rfl
    simp only [n1,n2,n3,n4,n5,e1,e2,e3,e4,e5,e6,e7,e8,lift,bind_ok] at run
    intro r o_
    subst o_
    cases sum : U64.checked_add size extra with
    | none => simp [sum,core.option.Try.branch,core.option.FromResidual.from_residual] at run
    | some v =>
      simp only [sum,bind_ok,core.option.Try.branch] at run
      rw [← Option.some.inj (got run)]
      exact fine v sum
  | Sixteenth =>
    simp only at run
    split at run
    · rename_i zero
      subst zero
      intro r _; exact Nat.zero_le _
    obtain ⟨part,pad,a,extra,e1,e2,e3,e4,e5,e6,e7,e8,fine⟩ := shared small 4#u8 6#u8 (by decide) (by decide)
    have n1 : UScalar.cast .U8 3#u8 = 3#u8 := rfl
    have n2 : (3#u8 : Std.U8) + 1#u8 = ok 4#u8 := by rfl
    have n3 : Std.U8.wrapping_add 3#u8 1#u8 = 4#u8 := by rfl
    have n4 : (2#u8 : Std.U8) * 3#u8 = ok 6#u8 := by rfl
    have n5 : Std.U8.wrapping_mul 2#u8 3#u8 = 6#u8 := by rfl
    simp only [n1,n2,n3,n4,n5,e1,e2,e3,e4,e5,e6,e7,e8,lift,bind_ok] at run
    intro r o_
    subst o_
    cases sum : U64.checked_add size extra with
    | none => simp [sum,core.option.Try.branch,core.option.FromResidual.from_residual] at run
    | some v =>
      simp only [sum,bind_ok,core.option.Try.branch] at run
      rw [← Option.some.inj (got run)]
      exact fine v sum

/-- **The room of an atom.** -/
theorem atom_slot {seg sect : Str} {flags : Std.U32} {size : Std.U64} {slack} {v : Std.U64} (small : size.val < 2^50) (frames : slack.frames.val ≤ 1000)
    (run : bald_macho_core.incremental_atom_slot seg sect flags size slack = ok v) : size.val ≤ v.val := by
  have max : Std.U64.max = 2^64 - 1 := by scalar_tac
  unfold bald_macho_core.incremental_atom_slot at run
  simp only [lift,bind_ok] at run
  split at run
  · unfold bald_incremental_slots.incremental_code_slot at run
    obtain ⟨o,o_,run⟩ := step run
    rw [← got run]
    cases o with
    | none => exact Nat.le_refl _
    | some r => exact level small o_ r rfl
  obtain ⟨b,_,run⟩ := step run
  cases b with
  | true =>
    rw [ite_eq_left rfl] at run
    split at run
    · rw [got run]
    have top : size.val*slack.frames.val ≤ 2^50*1000 := Nat.mul_le_mul (Nat.le_of_lt small) frames
    obtain ⟨p,a,a',p_⟩ := Straight.times64 size slack.frames (by omega)
    obtain ⟨q,b,q_⟩ := half p 1000#u64 (by decide)
    have q_ : q.val = p.val/1000 := q_
    obtain ⟨r,c,c',r_⟩ := Straight.plus64 size q (by omega)
    obtain ⟨t,d,d',t_⟩ := Straight.plus64 r 32#u64 (by change r.val+32 ≤ _; omega)
    have t_ : t.val = r.val+32 := t_
    simp only [a,a',b,c,c',d,d',lift,bind_ok] at run
    have goal : t.val ≤ v.val := by
      change UScalar.next_multiple_of t 8#u64 = _ at run
      unfold UScalar.next_multiple_of at run
      have spec := UScalar.checked_next_multiple_of_spec t 8#u64
      split at run
      · rename_i n n_
        rw [n_] at spec
        rw [← got run,spec.2]
        exact (UScalar.roundUp_spec _ _ (by decide)).1
      · simp at run
    omega
  | false =>
    obtain ⟨plain,_,run⟩ := step (show ((_ : Result Bool) >>= _) = ok v from run)
    split at run
    swap
    · rw [got run]
    cases plain with
    | false => rw [got (show ok size = ok v from run)]
    | true =>
    obtain ⟨_,_,run⟩ := step (show ((bald_macho_core.section_policy seg sect flags) >>= _) = ok v from run)
    obtain ⟨b1,_,run⟩ := step run
    cases b1 with
    | false => rw [got (show ok size = ok v from run)]
    | true =>
    obtain ⟨e,_,run⟩ := step (show (size / 8#u64 >>= _) = ok v from run)
    rw [← got (show ok _ = ok v from run)]
    have more : size.val ≤ (core.num.U64.saturating_add size e).val := by
      show size.val ≤ (UScalar.saturating_add size e).val
      unfold UScalar.saturating_add
      show _ ≤ (BitVec.ofNat 64 (Min.min (UScalar.max .U64) (size.val+e.val))).toNat
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by rw [UScalar.max_def]; exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)),UScalar.max_def]
      exact Nat.le_min.mpr ⟨by have := size.hBounds; show _ ≤ 2^64-1; omega,Nat.le_add_right ..⟩
    have spec := UScalar.checked_next_multiple_of_spec (core.num.U64.saturating_add size e) 16#u64
    show size.val ≤ (core.option.Option.unwrap_or (UScalar.checked_next_multiple_of (core.num.U64.saturating_add size e) 16#u64) core.num.U64.MAX).val
    split at spec
    · rename_i n n_
      rw [n_]
      show size.val ≤ n.val
      rw [spec.2]
      exact Nat.le_trans more (UScalar.roundUp_spec _ _ (by decide)).1
    · rename_i n_
      rw [n_]
      have := size.hBounds
      show size.val ≤ core.num.U64.MAX.val
      have : core.num.U64.MAX.val = 2^64-1 := rfl
      omega

end MachoSlotRoom
