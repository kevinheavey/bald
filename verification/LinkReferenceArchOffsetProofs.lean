import LinkReferenceArchOffsets

/-! A label can move by at most the total eligible shortening before it.
The search includes every consistent aligned base and has an input-only
bound. A proposed base must still pass the independent image audit. -/
namespace LinkReference.Arch.Infer

theorem removal_bound {v : View} {base es n saved} (ok : v.removed base es n = some saved) :
    n ≤ saved ∧ saved ≤ n + RiscV.saving es := by
  induction es generalizing n with
  | nil =>
    simp [View.removed] at ok
    simp [← ok]
  | cons e es ih =>
    rw [View.removed] at ok
    cases h : v.kept e base (e.site.offset - n) with
    | none => simp [h] at ok
    | some k =>
      by_cases room : e.kept ≤ k ∧ k ≤ e.site.width
      · simp [h,room.1,room.2] at ok
        have tail := ih ok
        rw [show RiscV.saving (e::es) = e.saving + RiscV.saving es by simp [RiscV.saving]]
        unfold RiscV.Edit.saving
        omega
      · simp [h,guard,room] at ok
        cases ok

/-- A candidate that explains the observed address under its decoded
widths is in the interval used by View.baseFor. This does not assume
that only one placement can explain a particular label. -/
theorem included {v : View} {base saved addr off k : Nat} {es}
    (pos : 0 < k) (aligned : base % k = 0)
    (probe : v.removed base es 0 = some saved) (explains : base + (off-saved) = addr) :
    ∃ i, firstIndex off addr k ≤ i ∧ i < endIndex off addr k (RiscV.saving es) ∧
      i*k = base := by
  have bound := (removal_bound probe).2
  have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)
  refine ⟨base/k,?_,?_,eq⟩
  · rw [firstIndex,Nat.div_le_iff_le_mul pos,eq]
    omega
  · apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le pos,eq]
    omega

/-- No address in the candidate file can enlarge the search beyond
one more probe than the maximum number of removed input bytes. -/
theorem probe_bound (off addr gain : Nat) {k : Nat} (pos : 0 < k) :
    endIndex off addr k gain - firstIndex off addr k ≤ gain+1 := by
  let i := firstIndex off addr k
  have low : addr-off ≤ i*k := by
    have a : addr-off + (k-1) ≤ i*k + k - 1 :=
      (Nat.div_le_iff_le_mul pos).mp (Nat.le_refl _)
    omega
  have scaled := Nat.le_mul_of_pos_right gain pos
  have bound : (addr - (off-gain))/k ≤ i+gain := by
    rw [Nat.div_le_iff_le_mul pos,Nat.add_mul]
    omega
  unfold endIndex
  omega

end LinkReference.Arch.Infer
