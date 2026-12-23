import Aeneas
import DynPlace

/-! Checked sums and rounding to a power of two on machine words, for any
translated crate. -/
open Aeneas Aeneas.Std Result
namespace Relr.Dynamic.Place.Extracted

theorem limit (n : Std.U64) : n.val < bound := n.bv.isLt

theorem bounded {x p : Nat} (h : valid p) : x &&& (p-1) = x % p := by
  obtain ⟨he,_⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [eq_of_beq he]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

private theorem disjointAdd (x y : Nat) (h : x &&& y = 0) : x ||| y = x + y := by
  induction y using Nat.div2Induction generalizing x with
  | ind y ih =>
    obtain rfl | pos := Nat.eq_zero_or_pos y
    · simp
    have rest := ih pos (x := x / 2) (by rw [← Nat.and_div_two, h])
    have low := Nat.and_mod_two_eq_one (a := x) (b := y)
    rw [h] at low
    rw [← Nat.mod_add_div (x ||| y) 2, Nat.or_mod_two, Nat.or_div_two, rest]
    rcases Nat.mod_two_eq_zero_or_one x with a|a <;>
      rcases Nat.mod_two_eq_zero_or_one y with b|b <;> simp [a,b] at low ⊢ <;> omega

theorem high (x y : BitVec 64) :
    (x &&& ~~~ y).toNat = x.toNat - (x &&& y).toNat := by
  have disjoint : (x &&& ~~~y).toNat &&& (x &&& y).toNat = 0 := by
    rw [← BitVec.toNat_and, BitVec.and_assoc, ← BitVec.and_assoc (~~~y),
      BitVec.and_comm (~~~y), BitVec.and_assoc x (~~~y), BitVec.not_and_self]
    simp
  have e := disjointAdd _ _ disjoint
  rw [← BitVec.toNat_or, ← BitVec.and_or_distrib_left, BitVec.not_or_self,
    BitVec.and_allOnes] at e
  omega

theorem lower (x mask : Std.U64) (p : Nat) (hp : valid p) (hm : mask.val = p-1) :
    (x &&& ~~~mask).val = x.val - x.val % p := by
  change (x.bv &&& ~~~ mask.bv).toNat = _
  rw [high, BitVec.toNat_and]
  change x.val - (x.val &&& mask.val) = _
  rw [hm, bounded hp]

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem maskOf (p : Std.U64) (hp : valid p.val) :
    ∃ m : Std.U64, p - 1#u64 = ok m ∧ m.val = p.val - 1 := by
  obtain ⟨m,h,hm,_⟩ := returned (Std.U64.sub_spec (x := p) (y := 1#u64) (valid_pos hp))
  exact ⟨m,h,hm⟩

theorem padded (x p : Nat) (hp : 0 < p) :
    x + (p-1) - ((x + (p-1)) % p) = Mir.up x p := by
  have small := Nat.mod_lt x hp
  have rest : (x + (p-1)) % p = (x % p + (p-1)) % p := by rw [Nat.mod_add_mod]
  rw [rest]
  dsimp only [Mir.up, Mir.skew, Nat.zero_mod, Nat.add_zero]
  have le := Nat.mod_le x p
  clear rest
  generalize x % p = r at *
  by_cases eq : r = 0
  · subst r
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    simp
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have less : ¬ x - r ≥ x := by omega
    simp only [less, ↓reduceIte]
    omega

theorem divides {p : Nat} (h : valid p) : p ∣ bound := by
  obtain ⟨hp,le⟩ := Bool.and_eq_true _ _ |>.mp h
  have lt : p < 2^64 := of_decide_eq_true le
  rw [eq_of_beq hp] at lt ⊢
  exact pow_dvd_pow _ (le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt))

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

end Relr.Dynamic.Place.Extracted
