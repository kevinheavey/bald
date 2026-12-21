import Aeneas

/-! Compute an inclusive width in natural numbers. Either the requested
slot budget bounds it, or a check must fail, including a full u64 span. -/
open Aeneas Aeneas.Std Result
namespace Ragged.Dense

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

abbrev convert := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from

theorem cast (host : Std.Usize.max = Std.U64.max) (n : Std.U64) :
    ∃ i, convert n = ok (.Ok i) ∧ i.val = n.val := by
  obtain ⟨out,run,yes,_⟩ := returned
    (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  obtain ⟨i,rfl,e⟩ := yes (by rw [host]; scalar_tac)
  exact ⟨i,run,e⟩

theorem diff (host : Std.Usize.max = Std.U64.max) (a b : Std.U64) :
    (b.val < a.val ∧ Std.U64.checked_sub b a = none) ∨
    (a.val ≤ b.val ∧ ∃ d, Std.U64.checked_sub b a = some d ∧
      d.val = b.val - a.val ∧ ∃ i, convert d = ok (.Ok i) ∧ i.val = b.val - a.val) := by
  have spec := Std.U64.checked_sub_bv_spec b a
  cases sub : Std.U64.checked_sub b a with
  | none =>
    rw [sub] at spec
    exact .inl ⟨spec,rfl⟩
  | some d =>
    rw [sub] at spec
    obtain ⟨le,eq,_⟩ := spec
    obtain ⟨i,run,val⟩ := cast host d
    exact .inr ⟨le,d,rfl,eq,i,run,val.trans eq⟩

def fits (a b : Std.U64) (budget : Std.Usize) : Prop :=
  a.val ≤ b.val ∧ b.val < a.val + budget.val

theorem width (host : Std.Usize.max = Std.U64.max) (a b : Std.U64) (budget : Std.Usize)
    (le : a.val ≤ b.val) (d : Std.U64) (eq : d.val = b.val - a.val) :
    (Std.U64.checked_add d 1#u64 = none ∧ ¬ fits a b budget) ∨
    ∃ w i, Std.U64.checked_add d 1#u64 = some w ∧ convert w = ok (.Ok i) ∧
      i.val = b.val - a.val + 1 ∧ (fits a b budget ↔ i ≤ budget) := by
  have spec := Std.U64.checked_add_bv_spec d 1#u64
  have one : (1#u64).val = 1 := by simp
  have bound : budget.val ≤ Std.U64.max := by rw [← host]; scalar_tac
  cases add : Std.U64.checked_add d 1#u64 with
  | none =>
    rw [add] at spec
    change Std.U64.max < _ at spec
    exact .inl ⟨rfl,by unfold fits; omega⟩
  | some w =>
    rw [add] at spec
    obtain ⟨_,v,_⟩ := spec
    obtain ⟨i,run,val⟩ := cast host w
    refine .inr ⟨w,i,rfl,run,by omega,?_⟩
    change fits a b budget ↔ i.val ≤ budget.val
    unfold fits
    omega

#print axioms diff
#print axioms width
end Ragged.Dense
