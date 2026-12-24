import BrokenChain

/-! If the search finds nothing that keeps a section whose recorded chain broke, a full link drops it.

`Covers` says what the closures in `settle` have to supply for that. Two faults were parts of it that did not hold:
a function that only the loader calls (`roots`), and a caller with a losing copy of the name (`callers`). -/
open Aeneas Aeneas.Std Result
namespace bald_elf_replace_imports_kept.rescue

variable {K : Type} [DecidableEq K]

/-- What a full link of the new inputs keeps: the roots, and what a section that stays refers to. -/
inductive Stays (root : Sec K → Prop) (refers : Sec K → Sec K → Prop) : Sec K → Prop where
  | root {s} : root s → Stays root refers s
  | through {p s} : Stays root refers p → refers p s → Stays root refers s

/-- A section defines a name that the search counts as used. -/
def Facts.Wanted (g : Facts K) (s : Sec K) : Prop := ∃ n ∈ g.defines s.1 s.2.2, g.used (bytes n) = true

/-- What the search is told covers what the full link sees, for the sections of objects that do not change. -/
structure Covers (g : Facts K) (changed : Sec K → Prop) (root : Sec K → Prop) (refers : Sec K → Sec K → Prop) : Prop where
  /-- The chain of a root holds, or its name counts as used: it is exported, `-u` or the command asks for it. -/
  roots : ∀ s, ¬changed s → root s → g.holds s.2.1 s.2.2 = true ∨ g.Wanted s
  /-- What a changed object refers to counts as used. -/
  used : ∀ p s, changed p → ¬changed s → refers p s → g.Wanted s
  /-- Every reference of an unchanged object is on the list of the section that it leads to, also if the object has a
  copy of its own that lost. -/
  callers : ∀ p s, ¬changed p → ¬changed s → refers p s → p ∈ g.callers s

/-- What stays has a chain that holds, or the search counts it as kept. -/
theorem stays_kept {g : Facts K} {changed root : Sec K → Prop} {refers : Sec K → Sec K → Prop} (covers : Covers g changed root refers)
    {s : Sec K} (stays : Stays root refers s) : ¬changed s → g.holds s.2.1 s.2.2 = true ∨ g.Kept s := by
  have wanted : ∀ {s}, g.Wanted s → g.Kept s := fun ⟨_,mem,used⟩ => .used mem used
  induction stays with
  | root h => exact fun same => (covers.roots _ same h).imp_right wanted
  | @through p s _ edge ih =>
    intro same
    refine .inr ?_
    by_cases moved : changed p
    · exact wanted (covers.used p s moved same edge)
    · have mem := covers.callers p s moved same edge
      exact (ih moved).elim (.intact mem) (.through mem)

variable {T Used Naming Recorded Holds F : Type} (cp : core.marker.Copy K) (eq_ : core.cmp.PartialEq K K) (refs : References T K)
  (usedFn : core.ops.function.Fn Used (Slice Std.U8) Bool) (namingFn : core.ops.function.Fn Naming (Slice Std.U8) (Slice K))
  (ownerFn : core.ops.function.Fn Recorded K Std.U32) (holdsFn : core.ops.function.Fn Holds (Std.U32 × Std.Usize) Bool)
  (firstFn : core.ops.function.FnMut F (Std.U32 × Std.Usize) Bool) (seen : F → List (Std.U32 × Std.Usize))

/-- **A section that `walk` gives up goes in a full link too**, if its own chain does not hold. -/
theorem walk_drops (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (first : Remembers firstFn seen) (start : Sec K) (own : g.Own start)
    (tell : ∀ a b, g.owner a = g.owner b → g.owner a ≠ core.num.U32.MAX → a = b) (most : Nat) (few : ∀ s, (g.callers s).length ≤ most)
    (fits : 1 + 256 * most ≤ Std.Usize.max) (t : T) (m : F) (fresh : seen m = [])
    {changed root : Sec K → Prop} {refers : Sec K → Sec K → Prop} (covers : Covers g changed root refers) (same : ¬changed start)
    (broke : g.holds start.2.1 start.2.2 = false) {t' : T}
    (gives_up : walk cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn start t ask m = ok (.Ok false,t')) : ¬Stays root refers start := by
  obtain ⟨r,_,run,exact_⟩ := walk_exact cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn seen g asks ask tells first start own tell most few
    fits t m fresh
  rw [gives_up,ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,_⟩ := run
  intro stays
  rcases stays_kept covers stays same with h | h
  · rw [broke] at h; cases h
  · cases exact_.mpr h

#print axioms stays_kept
#print axioms walk_drops
end bald_elf_replace_imports_kept.rescue
