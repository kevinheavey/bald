import LinkAllocation

/-! Reserving a suffix selects the last aligned start where all bytes
fit. In particular it leaves every possible earlier allocation available. -/
namespace LinkAllocation
open Mir

def Last (c : Cursor) (n a p : Nat) : Prop :=
  c.next ≤ p ∧ p % a = 0 ∧ p + n ≤ c.stop ∧ c.stop < p + n + a ∧
    ∀ y, y % a = 0 → y + n ≤ c.stop → y ≤ p

def suffix (c : Cursor) (n a : Nat) : Option Nat × Cursor :=
  let p := c.stop - n - (c.stop - n) % a
  if power a ∧ n ≤ c.stop ∧ c.next ≤ p then (some p,⟨c.next,p⟩) else (none,c)

private theorem floor {x a y : Nat} (aligned : y % a = 0) (le : y ≤ x) :
    y ≤ x - x % a := by
  have eq : x % a = (x - y) % a := by
    conv => lhs; rw [← Nat.add_sub_of_le le,← Nat.mod_add_mod,aligned,Nat.zero_add]
  have := Nat.mod_le (x-y) a
  omega

theorem suffix_exact (c : Cursor) (n a : Nat) (pow : power a) :
    let q : Request := ⟨n,a⟩
    ((suffix c n a).1 = none ↔ ¬ Fits c.next c.stop q) ∧
    match suffix c n a with
    | (none,after) => after = c
    | (some p,after) => Last c n a p ∧ after = ⟨c.next,p⟩ := by
  have pos : 1 ≤ a := by
    obtain ⟨eq,_⟩ := of_decide_eq_true pow
    rw [eq]
    exact Nat.two_pow_pos _
  have aligned : (c.stop - n - (c.stop - n) % a) % a = 0 := by
    have eq : c.stop - n - (c.stop - n) % a = a * ((c.stop - n) / a) := by
      have := Nat.div_add_mod (c.stop - n) a
      omega
    rw [eq,Nat.mul_mod_right]
  have small := Nat.mod_lt (c.stop - n) pos
  have low := Nat.mod_le (c.stop - n) a
  simp only [Fits,Request.a,Nat.max_eq_left pos,suffix]
  split
  · rename_i ok
    refine ⟨?_,⟨ok.2.2,aligned,by omega,by omega,?_⟩,rfl⟩
    · exact iff_of_false (by simp) (fun h => h ⟨_,ok.2.2,aligned,by omega⟩)
    · exact fun y div fits => floor div (by omega)
  · rename_i no
    refine ⟨⟨fun _ => ?_,fun _ => rfl⟩,rfl⟩
    rintro ⟨y,start,div,fits⟩
    exact no ⟨pow,by omega,Nat.le_trans start (floor div (by omega))⟩

/-- The maximum is divisible by both alignments, even if one is smaller. -/
theorem template_alignment (a : Nat) (pow : power a) :
    power (max a 8) ∧ 8 ∣ max a 8 ∧ a ∣ max a 8 := by
  obtain ⟨eq,_⟩ := of_decide_eq_true pow
  by_cases h : a ≤ 8
  · rw [Nat.max_eq_right h]
    refine ⟨by decide,Nat.dvd_refl _,?_⟩
    have log : Nat.log2 a ≤ 3 := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← eq]
      exact h
    rw [eq]
    exact Nat.pow_dvd_pow 2 log
  · rw [Nat.max_eq_left (by omega : 8 ≤ a)]
    refine ⟨pow,?_,Nat.dvd_refl _⟩
    have log : 3 ≤ Nat.log2 a := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← eq]
      exact (show 8 ≤ a by omega)
    rw [eq]
    exact Nat.pow_dvd_pow 2 log

end LinkAllocation
