import Contribution
import DynPlaceRefines
import LinkReferenceCommon
import RelrInput
import LinkRepairStore

/-! A serial output section aligns offsets from its own start. The
reference aligns virtual addresses. The two roundings agree because
the section's alignment is a multiple of each input alignment. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkReference.Packing Relr.Dynamic.Place
open bald_layout_user_placement
namespace LinkReference.Native
set_option maxHeartbeats 2000000

theorem valid_align {a : Nat} (dvd : a ∣ maxAlignment) : valid a := by
  obtain ⟨k,eq⟩ := alignment_power (n := 46) dvd
  have le := Nat.le_of_dvd (by decide : 0 < maxAlignment) dvd
  have fit : a < bound := le.trans_lt (by decide)
  simpa [valid,eq,Nat.log2_two_pow] using fit

theorem multiple {base n a : Nat} (le : base ≤ n)
    (pos : 0 < a) (aligned : a ∣ base) :
    base + Mir.up (n-base) a = roundTo a n := by
  obtain ⟨lo,rem,hi⟩ := rounded pos n
  have div := Nat.dvd_of_mod_eq_zero rem
  obtain ⟨start,zero,_,least⟩ := skew_min (n-base) 0 a pos
  rw [Nat.zero_mod] at zero least
  have upper := least (roundTo a n - base) (by omega) (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub div aligned))
  have divides := Nat.dvd_add aligned (Nat.dvd_of_mod_eq_zero zero)
  unfold Mir.up
  by_contra different
  have positive : 0 < roundTo a n - (base + Mir.skew (n-base) 0 a) := by omega
  have := Nat.le_of_dvd positive (Nat.dvd_sub div divides)
  omega

theorem scalar_ok {n : Nat} (fit : n < bound) : (scalar n : Std.U64).val = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fit)

private theorem checked (x a : Std.U64) (power : valid a.val) :
    Contribution.bald_arithmetic.Pow2Alignment.impl.checked_align_up a x =
      bald_arithmetic.checked_align_up_pow2 x a := by
  have pow : a.val.isPowerOfTwo := by
    rw [← Nat.isPowerOfTwo'_iff]
    simp only [Nat.isPowerOfTwo',decide_eq_true_eq]
    exact (eq_of_beq (Bool.and_eq_true _ _ |>.mp power).1).symm
  simp [bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,
    core.num.U64.is_power_of_two,UScalar.is_power_of_two,pow]
  rfl

/-- Both binning paths call this Rust function. Even an empty input
can fail if the alignment itself takes the offset past the limit. -/
theorem place_checked (x a size : Std.U64) (power : valid a.val) :
    let offset := Mir.up x.val a.val
    if offset < bound then
      if offset + size.val < bound then
        ∃ off next, Contribution.bald_arithmetic.offsets.place x a size = ok (.Ok (off,next)) ∧
          off.val = offset ∧ next.val = offset + size.val
      else Contribution.bald_arithmetic.offsets.place x a size = ok (.Err (toStr "output section size overflows u64"))
    else Contribution.bald_arithmetic.offsets.place x a size = ok (.Err (toStr "output section alignment overflows u64")) := by
  obtain ⟨res,run,eq⟩ := LinkRepair.Extracted.returns (Extracted.alignChecked x a power)
  simp only [Contribution.bald_arithmetic.offsets.place,checked x a power,run,bind_ok]
  split at eq
  · rename_i fits
    rw [ite_eq_left fits]
    obtain ⟨off,rfl,h⟩ := Option.map_eq_some_iff.mp eq
    have sum := Extracted.check off size
    simp only [h] at sum
    split at sum
    · rename_i fitsSize
      obtain ⟨next,step,hn⟩ := Option.map_eq_some_iff.mp sum
      rw [ite_eq_left fitsSize]
      refine ⟨off,next,?_,h,hn⟩
      simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok,lift,step]
    · rename_i large
      have none := Option.map_eq_none_iff.mp sum
      rw [ite_eq_right large]
      simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok,lift,none]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · rename_i large
    obtain rfl := Option.map_eq_none_iff.mp eq
    rw [ite_eq_right large]
    simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def advance (cursor alignment size : Nat) : Result (Std.U64 × Std.U64) := do
  let r ← Contribution.bald_arithmetic.offsets.place (scalar cursor) (scalar alignment) (scalar size)
  match r with
  | .Ok pair => ok pair
  | .Err _ => fail .panic

theorem advance_ok {base n a size : Nat} (le : base ≤ n)
    (power : a ∣ maxAlignment) (aligned : a ∣ base) (fit : roundTo a n + size < bound) :
    ∃ off next, advance (n-base) a size = ok (off,next) ∧
      base + off.val = roundTo a n ∧ base + next.val = roundTo a n + size := by
  have val := valid_align power
  have pos := valid_pos val
  have lower := (rounded pos n).1
  have roundedAt := multiple le pos aligned
  have aeq := scalar_ok (show a < bound from of_decide_eq_true (Bool.and_eq_true _ _ |>.mp val).2)
  have cur := scalar_ok (show n-base < bound by omega)
  have sz := scalar_ok (show size < bound by omega)
  have step := place_checked (scalar (n-base)) (scalar a) (scalar size) (by rwa [aeq])
  simp only [cur,aeq,sz] at step
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at step
  obtain ⟨off,next,run,addr,endPos⟩ := step
  exact ⟨off,next,by simp [advance,run],by omega,by omega⟩

end LinkReference.Native
