import DynPlaceMath

/-! Placement calculations for adjacent LOAD segments, including both
overflow exits. The alignment contract requires a representable power of two. -/
open Aeneas Aeneas.Std Result bald_layout_user_placement
open bald_layout_control bald_arithmetic
namespace Relr.Dynamic.Place.Extracted

theorem divides {p : Nat} (h : valid p) : p ∣ bound := by
  obtain ⟨hp,le⟩ := Bool.and_eq_true _ _ |>.mp h
  have lt : p < 2^64 := of_decide_eq_true le
  rw [eq_of_beq hp] at lt ⊢
  exact pow_dvd_pow _ (le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt))

theorem congruentDistance (f v p : Nat) (fp : f < bound) (h : valid p) :
    f + ((v + (bound-f)) % bound) % p = Mir.skew f v p := by
  have pos := valid_pos h
  obtain ⟨lo,eq,_,first⟩ := skew_min f v p pos
  rw [Nat.mod_mod_of_dvd _ (divides h)]
  let d := (v + (bound - f)) % p
  have small : d < p := Nat.mod_lt _ pos
  have value : (f+d) % p = v % p := by
    unfold d
    rw [Nat.add_mod_mod, show f + (v + (bound-f)) = v + bound by omega]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (divides h), Nat.add_zero, Nat.mod_mod]
  have le := first (f+d) (by omega) value
  let delta := f+d-Mir.skew f v p
  have add : Mir.skew f v p + delta = f + d := by unfold delta; omega
  have lt : delta < p := by omega
  have same : (v%p + delta) % p = v%p := by
    rw [← eq, Nat.mod_add_mod, add, value, eq]
  have lt' := Nat.mod_lt v pos
  by_cases large : p ≤ v % p + delta
  · rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega)] at same
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at same
    omega

theorem delta (f v p mask : Std.U64) (hp : valid p.val) (hm : mask.val = p.val-1) :
    f.val + (core.num.U64.wrapping_sub v f &&& mask).val =
      Mir.skew f.val v.val p.val := by
  change f.val + ((core.num.U64.wrapping_sub v f).val &&& mask.val) = _
  rw [hm, bounded hp, core.num.U64.wrapping_sub_val_eq]
  simpa [bound, Std.U64.size, Std.U64.numBits] using congruentDistance f.val v.val p.val (limit f) hp

theorem check (x y : Std.U64) :
    (Std.U64.checked_add x y).map UScalar.val =
      if x.val + y.val < bound then some (x.val+y.val) else none := by
  have h := Std.U64.checked_add_bv_spec x y
  cases e : Std.U64.checked_add x y with
  | none =>
    rw [e] at h
    change Std.U64.max < x.val + y.val at h
    rw [Std.U64.max, Std.U64.numBits] at h
    change 2^64-1 < x.val+y.val at h
    rw [ite_eq_right (by unfold bound; omega)]
    rfl
  | some z =>
    rw [e] at h
    obtain ⟨le,eq,_⟩ := h
    rw [Std.U64.max, Std.U64.numBits] at le
    change x.val+y.val ≤ 2^64-1 at le
    rw [ite_eq_left (by unfold bound; omega)]
    simp [eq]

theorem alignBound (x p : Nat) (h : valid p) :
    x + (p-1) < bound ↔ Mir.up x p < bound := by
  have hp := valid_pos h
  have hi := padded x p hp
  constructor
  · omega
  intro fits
  have dvd := Nat.dvd_of_mod_eq_zero (aligned x p hp).2.1
  have d := Nat.dvd_sub (divides h) dvd
  have le := Nat.le_of_dvd (by omega : 0 < bound - Mir.up x p) d
  have small := Nat.mod_lt (x+(p-1)) hp
  omega

theorem alignChecked (x p : Std.U64) (h : valid p.val) :
    checked_align_up_pow2 x p ⦃ z =>
      z.map UScalar.val =
        if Mir.up x.val p.val < bound then some (Mir.up x.val p.val) else none ⦄ := by
  obtain ⟨m,sub,hm⟩ := maskOf p h
  have pow : p.val.isPowerOfTwo := by
    rw [← Nat.isPowerOfTwo'_iff]
    simp only [Nat.isPowerOfTwo', decide_eq_true_eq]
    exact (eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1).symm
  have c := check x m
  simp only [hm, alignBound _ _ h] at c
  simp only [checked_align_up_pow2, Pow2Alignment.new, core.num.U64.is_power_of_two,
    UScalar.is_power_of_two, pow, bind_ok, Pow2Alignment.checked_align_up,
    lift, Pow2Alignment.align_down]
  cases e : Std.U64.checked_add x m with
  | none => rw [e] at c; simp_all
  | some a =>
    rw [e] at c
    split at c
    · simp [lower a m _ h hm, Option.some.inj c, padded _ _ (valid_pos h), *]
    · contradiction

def pads : SeparateCode → Std.U32 → Std.U32 → Bool
  | .Loadable, _, _ => true
  | .Code, prev, next => (prev &&& 1#u32) != (next &&& 1#u32)
  | .Off, _, _ => false

theorem padding (mode : SeparateCode) (prev next : Std.U32) :
    pads_between mode prev next = ok (pads mode prev next) := by
  have pf : bald_elf_types.PF_X = ok 1#u32 := by
    unfold bald_elf_types.PF_X
    change UScalar.shiftLeft 1#u32 0 = _
    unfold UScalar.shiftLeft
    rw [ite_eq_left (show 0 < UScalarTy.U32.numBits by decide)]
    congr 1
  cases mode <;> simp [pads_between, pads, pf, lift]

def fit (p : Nat × Nat) :=
  if p.1 < bound ∧ p.2 < bound then some p else none

def project (p : Std.U64 × Std.U64) := (p.1.val,p.2.val)

theorem together {u w : Option Std.U64} {a b : Nat}
    (left : u.map UScalar.val = if a < bound then some a else none)
    (right : w.map UScalar.val = if b < bound then some b else none) :
    (u.bind fun x => w.map fun y => (x.val,y.val)) = fit (a,b) := by
  unfold fit
  split at left <;> split at right <;>
    cases u <;> cases w <;> simp_all

theorem nonpadding (x f p mask : Std.U64) (h : valid p.val) (hm : mask.val = p.val-1) :
    let w := Std.U64.checked_add f (core.num.U64.wrapping_sub x f &&& mask)
    w.map (fun y => project (x,y)) = fit (x.val, Mir.skew f.val x.val p.val) := by
  have eq := check f (core.num.U64.wrapping_sub x f &&& mask)
  rw [delta f x p mask h hm] at eq
  exact together (u := some x) (by simp [limit]) eq

set_option maxHeartbeats 1500000 in
theorem segment (mode : SeparateCode) (prev next : Std.U32) (v f p : Std.U64)
    (h : valid p.val) :
    next_segment_start mode prev next v f p ⦃ r =>
      r.map project = fit (Mir.segment v.val f.val p.val (pads mode prev next)) ⦄ := by
  simp only [next_segment_start, padding, bind_ok, Mir.segment]
  split
  · obtain ⟨u,hu,eu⟩ := returned (alignChecked v p h)
    obtain ⟨w,hw,ew⟩ := returned (alignChecked f p h)
    have both := together eu ew
    cases u <;> cases w <;>
      simp_all [core.option.Try.branch, core.option.FromResidual.from_residual, project]
  · obtain ⟨m,sub,hm⟩ := maskOf p h
    simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, lift, sub, bind_ok]
    split
    · have eq := nonpadding v f p m h hm
      cases he : Std.U64.checked_add f (core.num.U64.wrapping_sub v f &&& m) <;>
        simp_all [core.option.Try.branch, core.option.FromResidual.from_residual]
    · have added := check v p
      cases e : Std.U64.checked_add v p with
      | none =>
        rw [e] at added
        split at added
        · contradiction
        · simp [core.option.Try.branch, core.option.FromResidual.from_residual, fit, *]
      | some z =>
        rw [e] at added
        split at added
        · have hz : z.val = v.val + p.val := Option.some.inj added
          have eq := nonpadding z f p m h hm
          cases he : Std.U64.checked_add f (core.num.U64.wrapping_sub z f &&& m) <;>
            simp_all [core.option.Try.branch, core.option.FromResidual.from_residual]
        · contradiction

#print axioms segment
#print axioms alignChecked

end Relr.Dynamic.Place.Extracted
