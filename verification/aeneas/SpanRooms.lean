import SpanShape
import LinkAllocationRefines

/-! Every aligned placement and every cut is checked at full width.
A second cut works on the actual returned room, including an empty tail. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans OverflowMode
namespace LinkAllocation.Extracted

def endAt (r : Room) : Nat := r.start.val + r.size.val

theorem roomPlacement (r : Room) (n : Std.U64) (a : Alignment) (valid : endAt r < Mir.bound) :
    r.place n a ⦃ out =>
      let q : Mir.Request := ⟨n.val, a.inner.val.val⟩
      match out with
      | none => ¬ Fits r.start.val (endAt r) q
      | some (p,tail) => First r.start.val q.a p.val ∧ tail.start.val = p.val + n.val ∧
          endAt tail = endAt r ⦄ := by
  obtain ⟨out,run,eq⟩ := returns (place r n a valid)
  rw [run,WP.spec_ok]
  cases out with
  | none => exact (room_exact _ (room r) valid).mp eq.symm
  | some pair =>
    have h := room_safe (r := room r) (q := ⟨n.val,a.inner.val.val⟩)
      (s := cut r pair) valid eq.symm
    exact h.2

def SplitAt (r : Room) (n p : Nat) : Option (Std.U64 × Room) → Prop
  | none => r.size.val < n + p
  | some (base,tail) =>
      n + p ≤ r.size.val ∧ base.val = r.start.val + p ∧
      tail.start.val = base.val + n ∧ endAt tail = endAt r

theorem splitAt (r : Room) (n p : Std.U64) (valid : endAt r < Mir.bound) :
    r.split n p ⦃ out => SplitAt r n.val p.val out ⦄ := by
  obtain ⟨out,run,eq⟩ := returns (divide r n p valid)
  rw [run,WP.spec_ok]
  by_cases small : r.size.val < n.val
  · cases out <;> simp [Mir.split,room,small,SplitAt] at eq ⊢
    omega
  by_cases short : r.size.val - n.val < p.val
  · cases out <;> simp [Mir.split,room,small,short,SplitAt] at eq ⊢
    omega
  cases out <;> simp [Mir.split,room,cut,small,short,SplitAt,endAt] at eq ⊢
  omega

theorem successive (r : Room) (n p m q : Std.U64) (valid : endAt r < Mir.bound) :
    r.split n p ⦃ out =>
      match out with
      | none => r.size.val < n.val + p.val
      | some (base,tail) => tail.split m q ⦃ next =>
          match next with
          | none => r.size.val < n.val + p.val + m.val + q.val
          | some (second,rest) =>
              r.start ≤ base ∧ base.val + n.val ≤ second.val ∧
              rest.start.val = second.val + m.val ∧ endAt rest = endAt r ⦄ ⦄ := by
  obtain ⟨out,run,first⟩ := returns (splitAt r n p valid)
  rw [run,WP.spec_ok]
  cases out with
  | none => exact first
  | some pair =>
    obtain ⟨base,tail⟩ := pair
    obtain ⟨_,start,stop,keep⟩ := first
    obtain ⟨next,again,second⟩ := returns (splitAt tail m q (keep ▸ valid))
    simp only [again,WP.spec_ok]
    cases next with
    | none =>
      unfold endAt at keep
      simp only [SplitAt] at second
      omega
    | some pair =>
      obtain ⟨_,later,finish,last⟩ := second
      exact ⟨show r.start.val ≤ base.val by omega,by omega,finish,last.trans keep⟩

/-- The branch used for non-power-of-two alignment reduces any offset
to the padding needed to reach the next block. -/
theorem paddingRemainder (rem : Std.U64) (a : Alignment) (small : rem.val < a.inner.val.val) :
    padding_needed rem a ⦃ p => p.val < a.inner.val.val ∧
      rem.val + p.val = if rem.val = 0 then 0 else a.inner.val.val ⦄ := by
  have nz := a.inner.property
  unfold padding_needed block_offset core.num.nonzero.RemU64NonZeroU64.rem
  step as ⟨m,eq⟩
  rw [Nat.mod_eq_of_lt small] at eq
  split
  · rename_i zero
    have h : rem.val = 0 := by rw [← eq,zero]; rfl
    simp [h]
    omega
  · rename_i nonzero
    have h : rem.val ≠ 0 := by scalar_tac
    obtain ⟨p,run,sub,_⟩ := returns
      (UScalar.sub_spec (x := a.inner.val) (y := m) (by omega))
    simp only [core.num.nonzero.NonZero.get,bind_ok,sub64 run,WP.spec_ok,ite_eq_right h]
    omega

#print axioms create
#print axioms roomPlacement
#print axioms splitAt
#print axioms successive
#print axioms paddingRemainder
#print axioms alignedOther
#print axioms advance

end LinkAllocation.Extracted
