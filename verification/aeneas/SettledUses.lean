import ListedCallers
import SettledObjects

/-! The names that a kept section of a changed object refers to count as used (`Sure.names`). This follows from what `settle`
returned (`Settled`) and from what `names` in `bald-elf-replace-resolve-kept` tells it.

`laid` are the sections that the patch lays out. A section with a definition that lost to another object's is one of them if a
local name leads there: `names` once skipped these, so that a patch could drop what they use. -/
open Aeneas Aeneas.Std SettledObjects ListedCallers
open bald_elf_replace_imports_kept.rescue (Sec)
namespace SettledUses

variable {K T : Type}

/-- An unchanged object refers to the section by a global name, whose definition there won. -/
def Named (o : K → Object) (owner : K → Std.U32) (wins : ListedCallers.Name → Option (K × Std.Usize)) (same : K → Prop) (s : Sec K) : Prop :=
  ∃ k p, same k ∧ Keeps o owner wins (k,owner k,p) s ∧ ¬same s.1

/-- What `names` tells `settle` about the changed objects. `place` numbers them, and `sizes` has the number of sections of each. -/
structure Asks (o : K → Object) (owner : K → Std.U32) (wins : ListedCallers.Name → Option (K × Std.Usize)) (same : K → Prop) (root : Sec K → Prop)
    (g : Rules T) (first : Nat → List Nat) (place : K → Nat) (sizes : List Nat) (laid : Nat → Nat → Prop) : Prop where
  /-- What a full link keeps is laid out. -/
  clear : ∀ s, Certain o owner wins same root s → laid (place s.1) s.2.2.val
  /-- Roots, and what an unchanged object names. -/
  first : ∀ s, ¬same s.1 → root s ∨ Named o owner wins same s → laid (place s.1) s.2.2.val → s.2.2.val ∈ first (place s.1)
  /-- What another changed object keeps by a global name is asked of it. -/
  uses : ∀ p s, ¬same p.1 → ¬same s.1 → p.1 ≠ s.1 → Keeps o owner wins p s → laid (place s.1) s.2.2.val →
    ∃ x ∈ g.uses (place p.1) p.2.2.val, x.1.val = place s.1 ∧ x.2.val = s.2.2.val
  /-- An object keeps its roots, -/
  roots : ∀ k r, ¬same k → ∀ x ∈ r, laid (place k) x → g.has (g.keep (place k) r) x = true
  /-- and what a section that it keeps refers to in it. -/
  inside : ∀ p s r, ¬same p.1 → p.1 = s.1 → Keeps o owner wins p s → g.has (g.keep (place p.1) r) p.2.2.val = true →
    laid (place s.1) s.2.2.val → g.has (g.keep (place p.1) r) s.2.2.val = true
  /-- It keeps none but its own sections. -/
  small : ∀ k r x, ¬same k → g.has (g.keep (place k) r) x = true → ∃ n, sizes[place k]? = some n ∧ x < n

/-- **`settle` keeps every section that a full link keeps of a changed object.** -/
theorem kept {o : K → Object} {owner : K → Std.U32} {wins : ListedCallers.Name → Option (K × Std.Usize)} {same : K → Prop} {root : Sec K → Prop}
    {g : Rules T} {first : Nat → List Nat} {place : K → Nat} {sizes : List Nat} {laid : Nat → Nat → Prop} {out : List (Option T)} {R : Nat → List Nat}
    (asks : Asks o owner wins same root g first place sizes laid) (settled : Settled g first sizes out R) (all : ∀ k, ¬same k → place k < out.length)
    {s : Sec K} (certain : Certain o owner wins same root s) : ¬same s.1 ∧ g.has (g.keep (place s.1) (R (place s.1))) s.2.2.val = true := by
  have there := asks.clear s certain
  induction certain with
  | root moved h => exact ⟨moved,asks.roots _ _ moved _ (settled.given _ _ (asks.first _ moved (.inl h) there)) there⟩
  | @named k p row s j a from_ mem symbol outside won moved =>
    exact ⟨moved,asks.roots j _ moved _ (settled.given _ _ (asks.first (j,owner j,a) moved
      (.inr ⟨k,p,from_,.global mem symbol outside won,moved⟩) there)) there⟩
  | @through p s certain keeps moved ih =>
    obtain ⟨from_,has⟩ := ih (asks.clear p certain)
    refine ⟨moved,?_⟩
    by_cases one : p.1 = s.1
    · exact one ▸ asks.inside p s _ from_ one keeps has there
    · obtain ⟨x,mem,object,section_⟩ := asks.uses p s from_ moved one keeps there
      obtain ⟨n,size,small⟩ := asks.small _ _ _ from_ has
      have met := settled.uses _ n _ size small (all _ from_) has x mem
      rw [object,section_] at met
      exact met.elim (fun root => asks.roots _ _ moved _ root there) id

/-- So the names that such sections refer to count as used, if `names` puts those of every section that `settle` keeps in `used`. -/
theorem names [DecidableEq K] {f : bald_elf_replace_imports_kept.rescue.Facts K} {o : K → Object} {wins : ListedCallers.Name → Option (K × Std.Usize)} {same : K → Prop}
    {root : Sec K → Prop} {g : Rules T} {first : Nat → List Nat} {place : K → Nat} {sizes : List Nat} {laid : Nat → Nat → Prop} {out : List (Option T)} {R : Nat → List Nat}
    (asks : Asks o f.owner wins same root g first place sizes laid) (settled : Settled g first sizes out R) (all : ∀ k, ¬same k → place k < out.length)
    (puts : ∀ k p row s, ¬same k → g.has (g.keep (place k) (R (place k))) p.val = true → row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s →
      ¬SectionTargets.Local s → f.used (bald_elf_replace_imports_kept.rescue.bytes ((o k).spelled (UScalar.cast .Usize row.sym))) = true)
    (k : K) (p : Std.Usize) (row : SectionTargets.Rela) (s : SectionTargets.Symbol) (certain : Certain o f.owner wins same root (k,f.owner k,p))
    (mem : row ∈ (o k).rows p) (symbol : (o k).symbols[row.sym.val]? = some s) (outside : ¬SectionTargets.Local s) :
    f.used (bald_elf_replace_imports_kept.rescue.bytes ((o k).spelled (UScalar.cast .Usize row.sym))) = true := by
  obtain ⟨moved,has⟩ := kept asks settled all certain
  exact puts k p row s moved has mem symbol outside

/-- What a walk from `roots` reaches among `n` sections. `bald_gc_edges::walk` does this for `live` (`Walk.closure`). -/
inductive From (edge : Nat → Nat → Prop) (roots : List Nat) (n : Nat) : Nat → Prop where
  | root {x} : x ∈ roots → x < n → From edge roots n x
  | step {x y} : From edge roots n x → edge x y → y < n → From edge roots n y

/-- An object keeps what a walk from its roots reaches. `edge k` says which of its sections one leads to. -/
def Walks (g : Rules T) (sizes : List Nat) (edge : Nat → Nat → Nat → Prop) : Prop :=
  ∀ k r x, g.has (g.keep k r) x = true ↔ ∃ n, sizes[k]? = some n ∧ From (edge k) r n x

theorem From.more {edge : Nat → Nat → Prop} {r r' : List Nat} {n x} (h : From edge r n x) (sub : ∀ x ∈ r, x ∈ r') : From edge r' n x := by
  induction h with
  | root mem small => exact .root (sub _ mem) small
  | step _ leads small ih => exact .step ih leads small

/-- So more roots keep no less, as `settle_exact` assumes. -/
theorem Walks.grows {g : Rules T} {sizes edge} (walks : Walks g sizes edge) : Grows g := fun k r r' s sub has => by
  obtain ⟨n,size,reach⟩ := (walks k r s).mp has
  exact (walks k r' s).mpr ⟨n,size,reach.more sub⟩

/-- And the last three parts of `Asks` hold, if the walk skips only what is not laid out. -/
theorem Walks.asks {o : K → Object} {owner : K → Std.U32} {wins : ListedCallers.Name → Option (K × Std.Usize)} {same : K → Prop}
    {g : Rules T} {place : K → Nat} {sizes : List Nat} {laid : Nat → Nat → Prop} {edge : Nat → Nat → Nat → Prop} (walks : Walks g sizes edge)
    (within : ∀ k x, laid k x → ∃ n, sizes[k]? = some n ∧ x < n)
    (leads : ∀ p s, ¬same p.1 → p.1 = s.1 → Keeps o owner wins p s → laid (place s.1) s.2.2.val → edge (place p.1) p.2.2.val s.2.2.val) :
    (∀ k r, ¬same k → ∀ x ∈ r, laid (place k) x → g.has (g.keep (place k) r) x = true) ∧
    (∀ p s r, ¬same p.1 → p.1 = s.1 → Keeps o owner wins p s → g.has (g.keep (place p.1) r) p.2.2.val = true →
      laid (place s.1) s.2.2.val → g.has (g.keep (place p.1) r) s.2.2.val = true) ∧
    ∀ k r x, ¬same k → g.has (g.keep (place k) r) x = true → ∃ n, sizes[place k]? = some n ∧ x < n := by
  refine ⟨fun k r _ x mem there => ?_,fun p s r moved one keeps has there => ?_,fun k r x _ has => ?_⟩
  · obtain ⟨n,size,small⟩ := within _ _ there
    exact (walks _ _ _).mpr ⟨n,size,.root mem small⟩
  · obtain ⟨n,size,reach⟩ := (walks _ _ _).mp has
    obtain ⟨m,size',small⟩ := within _ _ there
    obtain rfl : n = m := by rw [one,size'] at size; exact (Option.some.inj size).symm
    exact (walks _ _ _).mpr ⟨n,size,.step reach (leads p s moved one keeps there) small⟩
  · obtain ⟨n,size,reach⟩ := (walks _ _ _).mp has
    cases reach with
    | root _ small => exact ⟨n,size,small⟩
    | step _ _ small => exact ⟨n,size,small⟩

/-! The two objects of `ListedCallers.Example` meet the assumptions if the patch lays out both, and section 1 of object 1 is a root. It
keeps section 2 of its group, and asks object 0 for its section 0. -/
namespace Example
open ListedCallers.Example (object wins)

def rules : Rules (List Nat) where
  keep k r := if k < 2 then (if k = 1 ∧ (1 ∈ r ∨ 2 ∈ r) then [1,2] else []) ++ r.filter (· < 3) else []
  has t s := t.contains s
  uses k s := if k = 1 ∧ s = 1 then [(0#usize,0#usize)] else []
  whole _ _ := []

theorem edges {owner : Nat → Std.U32} {p s : Sec Nat} (h : Keeps object owner wins p s) :
    (p.1 = 1 ∧ p.2.2 = 1#usize ∧ s.1 = 0 ∧ s.2.2 = 0#usize) ∨ (p.1 = 1 ∧ s.1 = 1 ∧ (p.2.2 = 1#usize ∨ p.2.2 = 2#usize) ∧ (s.2.2 = 1#usize ∨ s.2.2 = 2#usize)) := by
  cases h with
  | @own k p row s mem symbol inside _ =>
    by_cases c : k = 1 ∧ p = 1#usize
    · simp only [object,c,and_self,ite_true,List.mem_singleton] at mem
      subst mem
      simp only [object] at symbol
      obtain rfl := Option.some.inj symbol
      simp [SectionTargets.Local] at inside
    · simp [object,c] at mem
  | @global k p row s j dest mem symbol outside won =>
    by_cases c : k = 1 ∧ p = 1#usize
    · simp only [wins] at won
      split at won
      · simp only [Option.some.injEq,Prod.mk.injEq] at won
        exact .inl ⟨c.1,c.2,won.1.symm,won.2.symm⟩
      · simp at won
    · simp [object,c] at mem
  | @group k l a b mem ha hb =>
    by_cases c : k = 1
    · simp only [object,c,ite_true,List.mem_singleton] at mem
      subst mem
      exact .inr ⟨c,c,by simpa using ha,by simpa using hb⟩
    · simp [object,c] at mem

/-- These objects keep what a walk reaches. -/
theorem walks : Walks rules [3,3] fun k x y => k = 1 ∧ (x = 1 ∨ x = 2) ∧ (y = 1 ∨ y = 2) := by
  intro k r x
  by_cases low : k < 2
  · have size : [3,3][k]? = some 3 := by obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
                                         all_goals rfl
    simp only [size,Option.some.injEq,exists_eq_left',rules,ite_eq_left low,List.contains_iff_mem,List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · split at h
        · rename_i c
          have y : x = 1 ∨ x = 2 := by simpa using h
          rcases c.2 with m | m
          · exact .step (.root m (by omega)) ⟨c.1,.inl rfl,y⟩ (by omega)
          · exact .step (.root m (by omega)) ⟨c.1,.inr rfl,y⟩ (by omega)
        · simp at h
      · exact .root h.1 h.2
    · intro h
      induction h with
      | root mem small => exact .inr ⟨mem,small⟩
      | @step x y _ e _ ih =>
        have c : k = 1 ∧ (1 ∈ r ∨ 2 ∈ r) := by
          refine ⟨e.1,?_⟩
          rcases ih with ih | ih
          · split at ih
            · rename_i c; exact c.2
            · simp at ih
          · rcases e.2.1 with q | q
            · exact .inl (q ▸ ih.1)
            · exact .inr (q ▸ ih.1)
        exact .inl (by rw [ite_eq_left c]; simpa using e.2.2)
  · have size : [3,3][k]? = none := List.getElem?_eq_none (by simp; omega)
    constructor
    · intro h; simp [rules] at h; omega
    · rintro ⟨n,h,_⟩; rw [size] at h; simp at h

set_option linter.defProp false in
def parts (owner : Nat → Std.U32) := walks.asks (o := object) (owner := owner) (wins := wins) (same := (2 ≤ ·)) (place := id)
  (laid := fun k s => k < 2 ∧ s < 3)
  (fun k x h => ⟨3,by obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
                      all_goals rfl,h.2⟩)
  (fun p s _ one h _ => by
    rcases edges h with h | h
    · rw [h.1,h.2.2.1] at one; simp at one
    · refine ⟨h.1,?_,?_⟩
      · rcases h.2.2.1 with q | q <;> simp [q]
      · rcases h.2.2.2 with q | q <;> simp [q])

theorem asks (owner : Nat → Std.U32) : Asks object owner wins (2 ≤ ·) (fun s => s.1 = 1 ∧ s.2.2 = 1#usize) rules
    (fun k => if k = 1 then [1] else []) id [3,3] (fun k s => k < 2 ∧ s < 3) where
  clear s h := by
    refine ⟨by cases h <;> (dsimp only [id] at *; omega),?_⟩
    cases h with
    | root _ h => simp [h.2]
    | named from_ mem symbol outside won =>
      rcases edges (.global (owner := owner) mem symbol outside won) with h | h <;> have := h.1 <;> dsimp only at this <;> omega
    | through _ h =>
      rcases edges h with h | h
      · simp [h.2.2.2]
      · rcases h.2.2.2 with h | h <;> simp [h]
  first s _ h _ := by
    rcases h with h | ⟨_,_,from_,h,_⟩
    · simp [h.1,h.2]
    · rcases edges h with h | h <;> have := h.1 <;> dsimp only at this <;> omega
  uses p s _ _ other h _ := by
    rcases edges h with h | h
    · exact ⟨(0#usize,0#usize),by simp [rules,h.1,h.2.1],by simp [h.2.2.1],by simp [h.2.2.2]⟩
    · exact absurd (h.1.trans h.2.1.symm) other
  roots := (parts owner).1
  inside := (parts owner).2.1
  small := (parts owner).2.2

end Example

#print axioms kept
#print axioms names
#print axioms Walks.grows
#print axioms Walks.asks
end SettledUses
