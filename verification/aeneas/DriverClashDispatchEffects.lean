import DriverClashDispatchEnter

/-! The nonempty-file contract concerns individual storage and
symbol operations, restricted to reached prefixes. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
namespace LinkReference.Equivalence.DriverClashDispatch

variable {ω R : Type} [bald_resolve_walk.Foreign ω]
  (names : region.Names (σ := ω)) (idx : Std.Usize) (base : Std.U32)
  (exclude : Bool) (i : Inputs (σ := ω)) (sink : Report (σ := ω) R)
  (start : State (Walk ω) R)

structure Effects : Prop where
  discarded : i.files.val.length ≤ i.discarded.val.length
  excluded : exclude = true → ∀ (f : Std.Usize), f.val < i.files.val.length →
    ∃ b, names.excludes true f false = ok b
  symbol :
    let tab := table names idx base false exclude
    ∀ (f : Std.Usize) t s n r, Files tab sink i start f.val (t,s,n,r) →
    f.val < i.files.val.length → ∀ lo hi t', tab.enter t f = ok ((lo,hi),t') → lo ≠ hi →
    ∀ file, i.files.val[f.val]? = some file → ∀ skip, tab.excludes t' f = ok skip →
    ∀ (a : Std.Usize) u v m h, Symbols tab sink i f file skip lo hi (t',s,n,r) a.val (u,v,m,h) →
    a.val < hi.val → Access tab sink i f file skip a u v m h

variable {names idx base exclude i sink start}

theorem available (arrays : Arrays names i) (limit : idx.val < 16)
    (active : ¬ Empty names idx i.files.val.length → Effects names idx base exclude i sink start) :
    Available (table names idx base false exclude) sink i start := by
  by_cases empty : Empty names idx i.files.val.length
  · exact vacant arrays limit empty
  have effects := active empty
  constructor
  · intro f t _ _ _ _ lt
    obtain ⟨_,_,_,ok_,_⟩ := enter limit (lt.trans_le arrays.rows) (lt.trans_le arrays.slots) t base exclude
    exact ⟨_,ok_⟩
  · intro f t s n r pre lt lo hi u entered ne
    refine ⟨lt.trans_le effects.discarded,?_,effects.symbol f t s n r pre lt lo hi u entered ne⟩
    by_cases on_ : exclude = true
    · subst exclude
      exact effects.excluded rfl f lt
    · have off : exclude = false := by simp [on_]
      subst exclude
      exact ⟨false,rfl⟩

#print axioms available
end LinkReference.Equivalence.DriverClashDispatch
