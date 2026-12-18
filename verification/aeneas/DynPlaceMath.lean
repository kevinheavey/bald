import LayoutScriptOutput
import LayoutUserPlacement
import DynPlace

open Aeneas Aeneas.Std Result bald_layout_user_placement
open bald_layout_script_output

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

theorem congruentValue (x addr p : Std.U64) (hp : valid p.val)
    (fits : Mir.skew x.val addr.val p.val < bound) :
    congruent x addr p ⦃ z => z.val = Mir.skew x.val addr.val p.val ⦄ := by
  obtain ⟨mask,sub,hm⟩ := maskOf p hp
  have hi := lower x mask _ hp hm
  have lo : (addr &&& mask).val = addr.val % p.val := by
    change addr.val &&& mask.val = _
    rw [hm, bounded hp]
  have safe : (x &&& ~~~mask).val + (addr &&& mask).val ≤ Std.U64.max := by
    dsimp only [Mir.skew] at fits
    rw [Std.U64.max, Std.U64.numBits]
    change _ ≤ 2^64-1
    unfold bound at fits
    split at fits <;> omega
  obtain ⟨cand,add,hc⟩ := returned (Std.U64.add_spec safe)
  rw [hi, lo] at hc
  simp only [congruent, sub, lift, bind_ok, add, Mir.skew, ← hc]
  split
  · simp only [WP.spec_ok]
    rw [ite_eq_left (by scalar_tac)]
  · rw [ite_eq_right (by scalar_tac)]
    apply Std.U64.add_spec
    rw [Std.U64.max, Std.U64.numBits]
    change _ ≤ 2^64-1
    dsimp only [Mir.skew, bound] at fits
    rw [← hc, ite_eq_right (by scalar_tac)] at fits
    omega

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

#print axioms congruentValue

end Relr.Dynamic.Place.Extracted
