import LayoutScriptOutput
import LayoutUserPlacement
import DynPlaceBits

open Aeneas Aeneas.Std Result bald_layout_user_placement
open bald_layout_script_output

namespace Relr.Dynamic.Place.Extracted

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

#print axioms congruentValue

end Relr.Dynamic.Place.Extracted
