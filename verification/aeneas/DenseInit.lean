import DenseAccess

/-! The constructor returns exactly as many holes as there are keys
in the inclusive interval. No endpoint increment is needed. -/
open Aeneas Aeneas.Std Result alloc.vec dense
namespace Ragged.Dense

variable {T : Type}

abbrev holes (T : Type) :=
  DenseRange.with_bounds.closure.Insts.CoreOpsFunctionFnMutTupleOption T

theorem empty (T : Type) (n : Std.Usize) :
    ∃ v, Vec.resize_with (holes T) (Vec.with_capacity (Option T) n) n () = ok v ∧
      v.val = List.replicate n.val none := by
  obtain ⟨v,run,values,_⟩ := returned (Vec.resize_with.constant (holes T)
    (Vec.with_capacity (Option T) n) n () none rfl)
  exact ⟨v,run,by simpa [Vec.with_capacity] using values⟩

def fresh (a b : Std.U64) (s : DenseRange T) : Prop :=
  s.base = a ∧ s.entries.val = List.replicate (b.val - a.val + 1) none

theorem bounds (host : Std.Usize.max = Std.U64.max) (T : Type) (a b : Std.U64)
    (budget : Std.Usize) :
    (fits a b budget ∧ ∃ s, DenseRange.with_bounds T a b budget = ok (some s) ∧ fresh a b s) ∨
    (¬ fits a b budget ∧ DenseRange.with_bounds T a b budget = ok none) := by
  rcases diff host a b with ⟨lt,sub⟩ | ⟨le,d,sub,val,_⟩
  · exact .inr ⟨by unfold fits; omega,by simp [DenseRange.with_bounds,sub,lift]⟩
  rcases width host a b budget le d val with ⟨endAt,no⟩ | ⟨w,i,endAt,conv,iw,iff⟩
  · exact .inr ⟨no,by simp [DenseRange.with_bounds,sub,endAt,lift]⟩
  unfold convert at conv
  by_cases h : i ≤ budget
  · obtain ⟨v,run,e⟩ := empty T i
    unfold holes at run
    refine .inl ⟨iff.mpr h,⟨a,v⟩,?_,rfl,by rw [← iw]; exact e⟩
    simp [DenseRange.with_bounds,lift,sub,endAt,conv,run]
    exact h
  · refine .inr ⟨mt iff.mp h,?_⟩
    simp [DenseRange.with_bounds,lift,sub,endAt,conv]
    exact fun le => (h le).elim

def spanOK (a b : Std.U64) (s : DenseRange T) :=
  ∀ k, legal s k ↔ a.val ≤ k.val ∧ k.val ≤ b.val

theorem fresh.empty {a b : Std.U64} {s : DenseRange T} (initial : fresh a b s) (le : a.val ≤ b.val) :
    spanOK a b s ∧ ∀ k, peek s k = none := by
  obtain ⟨base,contents⟩ := initial
  constructor
  · intro k
    simp only [legal,base,contents,List.length_replicate]
    omega
  · intro k
    simp [peek,contents,List.getElem?_replicate]
    split <;> simp

#print axioms empty
#print axioms bounds
#print axioms fresh.empty
end Ragged.Dense
