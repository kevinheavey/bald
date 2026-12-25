import BrokenChain

/-! If the search finds nothing that keeps a section whose recorded chain broke, a full link drops it.

`Covers` says what the closures in `settle` have to supply for that. Two faults were parts of it that did not hold:
a function that only the loader calls (`roots`), and a caller with a losing copy of the name (`callers`).
ListedCallers.lean derives it from what the objects say. -/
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
  /-- What a section of a changed object refers to counts as used, if that section stays. -/
  used : ∀ p s, changed p → ¬changed s → Stays root refers p → refers p s → g.Wanted s
  /-- Going backwards from a section, the search comes to every section of an unchanged object that stays and keeps it, also if
  that object has a copy of its own that lost. ListedCallers.lean shows this from what the objects say. -/
  callers : ∀ p s, ¬changed p → ¬changed s → Stays root refers p → refers p s → g.Reaches s p

/-- If the search comes to a section that is kept, it counts the first one as kept. -/
theorem kept_back {g : Facts K} {s p : Sec K} (reach : g.Reaches s p) (kept : g.holds p.2.1 p.2.2 = true ∨ g.Kept p) :
    g.holds s.2.1 s.2.2 = true ∨ g.Kept s := by
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact kept
  | head mem _ ih => exact .inr (ih.elim (.intact mem) (.through mem))

/-- What stays has a chain that holds, or the search counts it as kept. -/
theorem stays_kept {g : Facts K} {changed root : Sec K → Prop} {refers : Sec K → Sec K → Prop} (covers : Covers g changed root refers)
    {s : Sec K} (stays : Stays root refers s) : ¬changed s → g.holds s.2.1 s.2.2 = true ∨ g.Kept s := by
  have wanted : ∀ {s}, g.Wanted s → g.Kept s := fun ⟨_,mem,used⟩ => .used mem used
  induction stays with
  | root h => exact fun same => (covers.roots _ same h).imp_right wanted
  | @through p s from_ edge ih =>
    intro same
    by_cases moved : changed p
    · exact .inr (wanted (covers.used p s moved same from_ edge))
    · exact kept_back (covers.callers p s moved same from_ edge) (ih moved)

variable {T Used Naming Recorded Holds F : Type} (cp : core.marker.Copy K) (eq_ : core.cmp.PartialEq K K) (refs : References T K)
  (usedFn : core.ops.function.Fn Used (Slice Std.U8) Bool) (namingFn : core.ops.function.Fn Naming (Slice Std.U8) (Slice K))
  (ownerFn : core.ops.function.Fn Recorded K Std.U32) (holdsFn : core.ops.function.Fn Holds (Std.U32 × Std.Usize) Bool)
  (firstFn : core.ops.function.FnMut F (Std.U32 × Std.Usize) Bool) (seen : F → List (Std.U32 × Std.Usize))

/-- **A section that `walk` gives up goes in a full link too**, if its own chain does not hold. -/
theorem walk_drops (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (first : Remembers firstFn seen) (start : Sec K) (own : g.Own start)
    (tell : g.Apart start) (most : Nat) (few : ∀ s, (g.callers s).length ≤ most)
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

/-! All assumptions of `walk_drops` hold together. Object 0 has a section 0 that defines a name. Object 1 refers to it from its
section 1, and nothing refers to that. Every other number is
another spelling of object 1, with the same owner. -/
namespace Example

def term : alloc.vec.Vec Std.U8 := .from [102#u8] (by simp; scalar_tac)

def facts : Facts Nat where
  defines k a := if k = 0 ∧ a = 0#usize then [term] else []
  refers _ _ := []
  calls k n := if k ≠ 0 ∧ n.val = [102#u8] then [1#usize] else []
  used _ := false
  naming n := if n.val = [102#u8] then [1] else []
  owner k := if k = 0 then 0#u32 else 1#u32
  holds _ _ := false

theorem short {α : Type} (l : List α) (h : l.length ≤ 1) : l.length ≤ Std.Usize.max := by scalar_tac

def references : References Unit Nat where
  defined _ k a := ok (some (.from (facts.defines k a) (short _ (by unfold facts; dsimp only; split <;> simp))),())
  «local» _ k a := ok (some (.from (facts.refers k a) (short _ (by simp [facts]))),())
  callers _ k n := ok (some (.from (facts.calls k n) (short _ (by unfold facts; dsimp only; split <;> simp))),())

def pure_ {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B := ⟨⟨⟨fun _ a => ok (f a)⟩,fun _ a => ok (f a,())⟩,fun _ a => ok (f a)⟩
def named (n : Slice Std.U8) : Slice Nat := .from (facts.naming n) (short _ (by unfold facts; dsimp only; split <;> simp))
def visit : core.ops.function.FnMut (List (Std.U32 × Std.Usize)) (Std.U32 × Std.Usize) Bool :=
  ⟨⟨fun l p => ok (decide (p ∉ l))⟩,fun l p => ok (decide (p ∉ l),p :: l)⟩
def copies : core.marker.Copy Nat := ⟨{ clone := ok }⟩
def equal : core.cmp.PartialEq Nat Nat := { eq := fun a b => ok (decide (a = b)) }

theorem asks : Asks references facts where
  defined _ _ _ := ⟨_,_,rfl,fun _ h => by cases h; simp⟩
  «local» _ _ _ := ⟨_,_,rfl,fun _ h => by cases h; simp⟩
  callers _ _ _ := ⟨_,_,rfl,fun _ h => by cases h; simp⟩

theorem tells : Tells equal (pure_ facts.used) (pure_ named) (pure_ facts.owner) (pure_ fun p => facts.holds p.1 p.2) ⟨(),(),(),()⟩ facts where
  used _ := rfl
  naming _ := ⟨_,rfl,by simp [named]⟩
  owner _ := rfl
  holds _ _ := rfl
  same _ _ := rfl

/-- What the link sees: object 0 has the target of the only reference. -/
def refers (p s : Sec Nat) : Prop := p = (1,1#u32,1#usize) ∧ s = (0,0#u32,0#usize)

theorem callers (s : Sec Nat) : facts.callers s = if s.1 = 0 ∧ s.2.2 = 0#usize then [(1,1#u32,1#usize)] else [] := by
  by_cases h : s.1 = 0 ∧ s.2.2 = 0#usize
  · have max : (1#u32 : Std.U32) ≠ core.num.U32.MAX := by decide
    simp [Facts.callers,Facts.other,facts,term,bytes,alloc.vec.Vec.deref,h.1,h.2,max]
  · simp [Facts.callers,facts,h]

abbrev start : Sec Nat := (0,0#u32,0#usize)
abbrev caller : Sec Nat := (1,1#u32,1#usize)

theorem reached {s : Sec Nat} (h : facts.Reaches start s) : s = start ∨ s = caller := by
  induction h with
  | refl => exact .inl rfl
  | tail _ mem ih => rcases ih with rfl | rfl <;> simp [callers] at mem; exact .inr mem

example : ¬Stays (fun _ => False) refers start := by
  have covers : Covers facts (fun _ => False) (fun _ => False) refers :=
    ⟨fun _ _ h => h.elim,fun _ _ h => h.elim,fun p s _ _ _ h => by obtain ⟨rfl,rfl⟩ := h; exact .single (callers _ ▸ by simp)⟩
  have own : facts.Own start := ⟨rfl,by decide⟩
  have apart : facts.Apart start := by
    have met : ∀ k, facts.Met start k → k = 0 ∨ k = 1 := by
      rintro k (h | ⟨n,h⟩)
      · exact .inl h
      · unfold facts at h; dsimp only at h; split at h <;> simp at h; exact .inr h
    intro a b ma mb same _
    rcases met a ma with rfl | rfl <;> rcases met b mb with rfl | rfl <;> simp [facts] at same ⊢
  have remembers : Remembers visit id := fun f p => ⟨p :: f,rfl,by simp⟩
  have few (s : Sec Nat) : (facts.callers s).length ≤ 1 := by rw [callers]; split <;> simp
  obtain ⟨r,_,run,answer⟩ := walk_exact copies equal references (pure_ facts.used) (pure_ named) (pure_ facts.owner)
    (pure_ fun p => facts.holds p.1 p.2) visit id facts asks ⟨(),(),(),()⟩ tells remembers start own apart 1 few (by scalar_tac) () [] rfl
  have gives_up : r = .Ok false := by
    cases r with
    | Ok b => cases b with
      | false => rfl
      | true =>
        have kept (s : Sec Nat) (h : facts.Kept s) : s ≠ start ∧ s ≠ caller := by
          induction h with
          | used _ h => simp [facts] at h
          | intact _ h => simp [facts] at h
          | through mem _ ih => rw [callers] at mem; split at mem <;> simp at mem; exact absurd mem ih.2
        exact absurd rfl (kept _ (answer.mp rfl)).1
    | Err _ =>
      rcases answer with ⟨_,_,_,_,_,h | h | h⟩ | ⟨l,long,once,all⟩
      · simp [references] at h
      · simp [references] at h
      · simp [references] at h
      · have := (List.subperm_of_subset once (l₂ := [pair start,pair caller]) fun p mem => by
          obtain ⟨s,inside,rfl⟩ := List.mem_map.mp mem
          rcases reached (all s inside) with rfl | rfl <;> simp).length_le
        simp [long] at this
  exact walk_drops copies equal references (pure_ facts.used) (pure_ named) (pure_ facts.owner) (pure_ fun p => facts.holds p.1 p.2)
    visit id facts asks ⟨(),(),(),()⟩ tells remembers start own apart 1 few (by scalar_tac) () [] rfl covers id rfl (gives_up ▸ run)

end Example

#print axioms stays_kept
#print axioms walk_drops
end bald_elf_replace_imports_kept.rescue
