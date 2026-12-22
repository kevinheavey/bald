import StubBytes
import ValidatePool

/-! Which bytes a sorted sweep of nested intervals gives to one owner alone, and where a merged string may start. -/
open Aeneas Aeneas.Std Result bald_validate_pool
namespace SweepSpan

/-- The start of the whole string exists exactly when it lies past the plain bytes and is aligned. -/
theorem started (position before plain alignment : Std.U64) :
    ∃ o, candidate position before plain alignment = ok o ∧ ∀ r : Std.U64, o = some r ↔
      (r.val : Int) = position.val - before.val ∧ plain.val ≤ r.val ∧ alignment.val ∣ r.val := by
  have h := Std.U64.checked_sub_bv_spec position before
  cases e : U64.checked_sub position before with
  | none =>
    rw [e] at h
    refine ⟨none,by simp [candidate,e,lift,core.option.Option.filter],fun r => ?_⟩
    simp only [reduceCtorEq,false_iff]
    have h : position.val < before.val := h
    omega
  | some z =>
    rw [e] at h
    obtain ⟨le,is,_⟩ := h
    have run : candidate position before plain alignment = ok (if plain.val ≤ z.val ∧ alignment.val ∣ z.val then some z else none) := by
      by_cases a : plain.val ≤ z.val <;> by_cases b : alignment.val ∣ z.val <;>
        simp [candidate,e,lift,core.option.Option.filter,candidate.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U64Bool.call_once,
          a,b,core.num.U64.is_multiple_of,UScalar.is_multiple_of] <;> simp_all [Nat.dvd_iff_mod_eq_zero]
    refine ⟨_,run,fun r => ?_⟩
    split
    · rename_i c
      rw [Option.some.injEq,UScalar.eq_equiv]
      constructor
      · intro e; rw [← e]; exact ⟨by omega,c⟩
      · rintro ⟨e,_⟩; omega
    · rename_i c
      simp only [reduceCtorEq,false_iff]
      rintro ⟨e,f⟩
      have : r.val = z.val := by omega
      exact c (this ▸ f)

/-- With `furthest` and `second` the two greatest ends so far, the next span holds the bytes which exactly one
interval covers, among this one and those which reach that far. The furthest interval owns it. -/
theorem advanced (s : Sweep) (site : Std.Usize) (start stop next : Std.U64) (order : s.second.val ≤ s.furthest.val) :
    ∃ span s', s.advance site start stop next = ok (span,s') ∧
      s'.furthest.val = max s.furthest.val stop.val ∧
      s'.second.val = min s.furthest.val (max stop.val s.second.val) ∧
      s'.owner = (if s.furthest.val < stop.val then site else s.owner) ∧
      ∀ x : Nat, (span.start.val ≤ x ∧ x < span.end.val) ↔ start.val ≤ x ∧ x < next.val ∧
        (if x < s.furthest.val then 1 else 0) + (if x < s.second.val then 1 else 0) + (if x < stop.val then 1 else 0) = 1 := by
  have hi (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by simp
  have lo (a b : Std.U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val := by simp
  have same : (stop > s.furthest) = (s.furthest.val < stop.val) := rfl
  by_cases c : s.furthest.val < stop.val
  · refine ⟨_,_,by simp only [Sweep.advance,same,c,ite_true,lift,bind_ok]; rfl,?_,?_,by simp only [c,ite_true],fun x => ?_⟩
    · change stop.val = _; omega
    · change s.furthest.val = _; omega
    · simp only [hi,lo]; split_ifs <;> omega
  · refine ⟨_,_,by simp only [Sweep.advance,same,c,ite_false,lift,bind_ok]; rfl,?_,?_,by simp only [c,ite_false],fun x => ?_⟩
    · change s.furthest.val = _; omega
    · simp only [hi]; omega
    · simp only [hi,lo]; split_ifs <;> omega

#print axioms started
#print axioms advanced

end SweepSpan
