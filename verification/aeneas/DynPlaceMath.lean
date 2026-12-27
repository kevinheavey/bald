import LayoutScriptOutput
import LayoutUserPlacement
import DynPlaceBits

open Aeneas Aeneas.Std Result bald_layout_user_placement
open bald_layout_script_output

namespace Relr.Dynamic.Place.Extracted

/- The unchecked translation wraps both mask subtractions and both sums.
Only identify the bit patterns when the corresponding checked operation succeeds. -/
theorem maskBoth (p : Std.U64) (hp : valid p.val) :
    ∃ m : Std.U64, (p - 1#u64 = ok m ∧ Std.U64.wrapping_sub p 1#u64 = m) ∧
      m.val = p.val - 1 := by
  obtain ⟨m,sub,hm⟩ := maskOf p hp
  have e := UScalar.sub_equiv p 1#u64
  rw [sub] at e
  exact ⟨m,⟨sub,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩,hm⟩

private theorem sumBoth {x y z : Std.U64} (add : x + y = ok z) :
    x + y = ok z ∧ Std.U64.wrapping_add x y = z := by
  have e := UScalar.add_equiv x y
  rw [add] at e
  exact ⟨add,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

theorem congruentValue (x addr p : Std.U64) (hp : valid p.val)
    (fits : Mir.skew x.val addr.val p.val < bound) :
    congruent x addr p ⦃ z => z.val = Mir.skew x.val addr.val p.val ⦄ := by
  obtain ⟨mask,sub,hm⟩ := maskBoth p hp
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
  simp only [congruent, sub, lift, bind_ok, sumBoth add, Mir.skew, ← hc]
  split
  · simp only [WP.spec_ok]
    rw [ite_eq_left (by scalar_tac)]
  · rw [ite_eq_right (by scalar_tac)]
    have room : cand.val + p.val ≤ Std.U64.max := by
      rw [Std.U64.max, Std.U64.numBits]
      change _ ≤ 2^64-1
      dsimp only [Mir.skew, bound] at fits
      rw [← hc, ite_eq_right (by scalar_tac)] at fits
      omega
    obtain ⟨z,step,hz⟩ := returned (Std.U64.add_spec room)
    simp only [sumBoth step, WP.spec_ok, hz]

#print axioms maskBoth
#print axioms congruentValue

end Relr.Dynamic.Place.Extracted
