import LayoutTypes

/-! The private fields of GlobalSymbols are visible in this extraction.
The only abstract types in SymtabPlan concern the optional origins.
Nothing here interprets a symbol's binding or decides which ones to localize. -/
namespace DriverGlobalsView
open Aeneas Aeneas.Std Result bald_layout_types bald_layout_types.bald_layout_records

variable {T : Type}

/-- Exact boundary of the Option consumed by layout-assign-finish. -/
theorem construct (v : alloc.vec.Vec T) (n : Std.Usize) :
    GlobalSymbols.new v n = ok (if n.val ≤ v.val.length then some ⟨v,n⟩ else none) := by
  simp [GlobalSymbols.new,core.bool.Bool.then_some]

theorem refused (v : alloc.vec.Vec T) (n : Std.Usize) :
    GlobalSymbols.new v n = ok none ↔ v.val.length < n.val := by
  rw [construct]
  split <;> simp_all

/-- Package only the invariant established by the constructor. -/
abbrev Bounded (T : Type) := {g : GlobalSymbols T // g.local_count.val ≤ g.records.val.length}

theorem accepted (v : alloc.vec.Vec T) (n : Std.Usize) :
    n.val ≤ v.val.length ↔ ∃ g : Bounded T, GlobalSymbols.new v n = ok (some g.val) := by
  rw [construct]
  constructor
  · intro h
    exact ⟨⟨⟨v,n⟩,h⟩,by rw [ite_eq_left h]⟩
  · rintro ⟨g,h⟩
    split at h
    · assumption
    · simp at h

theorem access (g : GlobalSymbols T) :
    GlobalSymbols.impl.local_count g = ok g.local_count ∧
    GlobalSymbols.Insts.CoreOpsDerefDerefSlice.deref g = ok g.records.deref ∧
    g.records.deref.val = g.records.val ∧
    (Slice.len g.records.deref).val = g.records.val.length := by
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [alloc.vec.Vec.deref]
  · simp [alloc.vec.Vec.deref]

abbrev Symbol := bald_elf_abi.Sym × Slice Std.U8

variable {σ : Type} [bald_layout_types.Foreign σ]

theorem globals (p : SymtabPlan (σ := σ)) :
    SymtabPlan.globals p = ok (p.global_syms.records.deref,p.global_syms.local_count) := by
  simp [SymtabPlan.globals, GlobalSymbols.impl.local_count,
    GlobalSymbols.Insts.CoreOpsDerefDerefSlice.deref]

/-- Keep the exact vector, prefix and all row positions through the
SymtabPlan literal. Neither origins nor local chunks affect this read. -/
theorem finish (p : SymtabPlan (σ := σ)) (v : alloc.vec.Vec Symbol) (n : Std.Usize)
    (fits : n.val ≤ v.val.length) :
    ∃ g : Bounded Symbol, GlobalSymbols.new v n = ok (some g.val) ∧
      g.val.records = v ∧ g.val.local_count = n ∧
      SymtabPlan.globals {p with global_syms := g.val} = ok (v.deref,n) ∧
      (Slice.len v.deref).val = v.val.length ∧
      ∀ i : Nat, v.deref.val[i]? = v.val[i]? := by
  refine ⟨⟨⟨v,n⟩,fits⟩,?_,rfl,rfl,globals _,(access (GlobalSymbols.mk v n)).2.2.2,fun _ => by simp [alloc.vec.Vec.deref]⟩
  rw [construct,ite_eq_left fits]

#print axioms construct
#print axioms refused
#print axioms accepted
#print axioms access
#print axioms globals
#print axioms finish
end DriverGlobalsView
