import DroppedSection
import SectionTargets

/-! What the search is told covers what a full link sees (`Covers`). Here that follows from what the objects say: the
relocations of their sections, their symbols and their section groups. What Bald notes of that is in `Listed`, `Sure` and
`Rooted`. -/
open Aeneas Aeneas.Std Result
namespace ListedCallers
open bald_elf_replace_imports_kept bald_elf_replace_imports_kept.rescue bald_elf_replace_references

abbrev Name := alloc.vec.Vec Std.U8

/-- What an unchanged object says. -/
structure Object where
  /-- The relocations of each section, and for a function those of its unwind record. -/
  rows : Std.Usize → List SectionTargets.Rela
  symbols : List SectionTargets.Symbol
  /-- The name of a symbol, by its index. -/
  spelled : Std.Usize → Name
  /-- The loaded sections of each group. -/
  groups : List (List Std.Usize)

variable {K : Type} [DecidableEq K]

/-- How a section keeps another one in a full link. `wins` gives the section of the definition that a global name leads to. -/
inductive Keeps (o : K → Object) (owner : K → Std.U32) (wins : Name → Option (K × Std.Usize)) : Sec K → Sec K → Prop where
  /-- A relocation against a local symbol. -/
  | own {k p row s} : row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s → SectionTargets.Local s → SectionTargets.Here s →
      Keeps o owner wins (k,owner k,p) (k,owner k,UScalar.cast .Usize s.shndx)
  /-- One against a global name. The object can define that too, and another definition win. -/
  | global {k p row s j dest} : row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s → ¬SectionTargets.Local s →
      wins ((o k).spelled (UScalar.cast .Usize row.sym)) = some (j,dest) → Keeps o owner wins (k,owner k,p) (j,owner j,dest)
  /-- Sections of one group stay together. -/
  | group {k l a b} : l ∈ (o k).groups → a ∈ l → b ∈ l → Keeps o owner wins (k,owner k,a) (k,owner k,b)

/-- What an object's section refers to, as `of` tells it (`SectionTargets.of_exact`). -/
def Object.targets (o : Object) (p : Std.Usize) : List Target := (o.rows p).flatMap (SectionTargets.targets p o.symbols)

/-- `Facts::of` and the list of the objects that name a name keep what they are told of the `same` objects: those that neither the
edit nor an earlier patch laid out whole. (The names that kept sections of the others refer to count as used.) A section that is
not `there` counts for nothing: the full link before the edit left it out, and no patch laid out sections of its object since. -/
structure Listed (g : Facts K) (o : K → Object) (wins : Name → Option (K × Std.Usize)) (same : K → Prop) (there : K → Std.Usize → Prop) : Prop where
  sections : ∀ k p a, same k → there k p → .Section a ∈ (o k).targets p → p ∈ g.refers k a
  /-- As `group` tells it (`SectionTargets.group_exact`). -/
  groups : ∀ k l pair, same k → l ∈ (o k).groups → pair ∈ SectionTargets.ring l → pair.1 ∈ g.refers k pair.2
  names : ∀ k p i, same k → there k p → .Name i ∈ (o k).targets p →
    k ∈ g.naming (bytes ((o k).spelled i)) ∧ p ∈ g.calls k (bytes ((o k).spelled i))
  /-- If the search meets an object without an owner, it counts as incomplete, and the link runs in full. -/
  owned : ∀ k n, same k → k ∈ g.naming n → g.owner k ≠ core.num.U32.MAX
  /-- A definition that won is on the list of its section, if another object names it. -/
  defines : ∀ n j a k, same j → wins n = some (j,a) → k ≠ j → k ∈ g.naming (bytes n) → n ∈ g.defines j a
  /-- An object has one symbol for a global name. So if its own definition won, that is the one of the relocation. -/
  single : ∀ k p row s a, same k → row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s → ¬SectionTargets.Local s →
    wins ((o k).spelled (UScalar.cast .Usize row.sym)) = some (k,a) → SectionTargets.Here s ∧ a = UScalar.cast .Usize s.shndx

private theorem back {g : Facts K} {o : K → Object} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} {there : K → Std.Usize → Prop} (listed : Listed g o wins same there) {k p row s} (kept : same k) (at_ : there k p)
    (row_ : row ∈ (o k).rows p) (symbol : (o k).symbols[row.sym.val]? = some s) (here : SectionTargets.Here s) :
    g.Reaches (k,g.owner k,UScalar.cast .Usize s.shndx) (k,g.owner k,p) := by
  by_cases self : s.shndx.val = p.val
  · have : UScalar.cast .Usize s.shndx = p := UScalar.eq_of_val_eq (by simpa using self)
    rw [this]; exact .refl
  · refine .single (List.mem_append_left _ (List.mem_map_of_mem (listed.sections k p _ kept at_ ?_)))
    exact List.mem_flatMap.mpr ⟨row,row_,by simp [SectionTargets.targets,symbol,here,self]⟩

/-- **The search comes to every section that keeps another one.** -/
theorem callers_listed {g : Facts K} {o : K → Object} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} {there : K → Std.Usize → Prop} (listed : Listed g o wins same there) {p s : Sec K}
    (from_ : same p.1) (at_ : there p.1 p.2.2) (target : same s.1) (keeps : Keeps o g.owner wins p s) : g.Reaches s p := by
  cases keeps with
  | own row symbol _ here => exact back listed from_ at_ row symbol here
  | @global k p row s j dest mem symbol outside won =>
    by_cases one : k = j
    · subst one
      obtain ⟨here,rfl⟩ := listed.single k p row s dest from_ mem symbol outside won
      exact back listed from_ at_ mem symbol here
    · have told : Target.Name (UScalar.cast .Usize row.sym) ∈ (o k).targets p :=
        List.mem_flatMap.mpr ⟨row,mem,by simp [SectionTargets.targets,symbol,outside]⟩
      obtain ⟨naming,calls⟩ := listed.names k p _ from_ at_ told
      refine .single (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,listed.defines _ j dest k target won one naming,?_⟩))
      refine List.mem_flatMap.mpr ⟨k,naming,?_⟩
      rw [Facts.other,ite_eq_right (not_or.mpr ⟨listed.owned k _ from_ naming,one⟩)]
      exact List.mem_map_of_mem calls
  | @group k l a b mem ha hb =>
    have ring := SectionTargets.ring_reaches ha hb
    induction ring with
    | refl => exact .refl
    | @tail c d _ pair ih =>
      have inside : c ∈ l := (List.of_mem_zip pair).1
      exact .head (List.mem_append_left _ (List.mem_map_of_mem (listed.groups k l (c,d) from_ mem pair))) (ih inside from_)

/-- The sections that a patch takes for kept in the objects that it lays out (`names` in `bald-elf-replace-resolve-kept`):
roots, those with a definition that an unchanged object names, and what these keep in such objects. -/
inductive Certain (o : K → Object) (owner : K → Std.U32) (wins : Name → Option (K × Std.Usize)) (same : K → Prop) (root : Sec K → Prop) :
    Sec K → Prop where
  | root {s} : ¬same s.1 → root s → Certain o owner wins same root s
  | named {k p row s j a} : same k → row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s → ¬SectionTargets.Local s →
      wins ((o k).spelled (UScalar.cast .Usize row.sym)) = some (j,a) → ¬same j → Certain o owner wins same root (j,owner j,a)
  | through {p s} : Certain o owner wins same root p → Keeps o owner wins p s → ¬same s.1 → Certain o owner wins same root s

omit [DecidableEq K] in
/-- No section of these objects that a full link keeps is missing there. -/
theorem certain {o : K → Object} {owner : K → Std.U32} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} {root : Sec K → Prop}
    {s : Sec K} (stays : Stays root (Keeps o owner wins) s) : ¬same s.1 → Certain o owner wins same root s := by
  induction stays with
  | root h => exact fun moved => .root moved h
  | @through p s _ keeps ih =>
    intro moved
    by_cases from_ : same p.1
    · cases keeps with
      | own => exact absurd from_ moved
      | global row symbol outside won => exact .named from_ row symbol outside won moved
      | group => exact absurd from_ moved
    · exact .through (ih from_) keeps moved

/-- What the search is told of the objects that the patch lays out. -/
structure Sure (g : Facts K) (o : K → Object) (wins : Name → Option (K × Std.Usize)) (same : K → Prop) (root : Sec K → Prop) : Prop where
  /-- The names that a kept section refers to count as used. -/
  names : ∀ k p row s, Certain o g.owner wins same root (k,g.owner k,p) → row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s →
    ¬SectionTargets.Local s → g.used (bytes ((o k).spelled (UScalar.cast .Usize row.sym))) = true
  /-- The definition of such a name is on the list of its section. -/
  defines : ∀ n j a, same j → wins n = some (j,a) → g.used (bytes n) = true → n ∈ g.defines j a

/-- What makes a section a root: something about itself, such as `.init_array`, or a name that the command asks for or the
program exports. -/
def Root (own : Sec K → Prop) (asked : Name → Prop) (owner : K → Std.U32) (wins : Name → Option (K × Std.Usize)) (s : Sec K) : Prop :=
  own s ∨ ∃ n, asked n ∧ wins n = some (s.1,s.2.2) ∧ s.2.1 = owner s.1

/-- What the search is told of roots. -/
structure Rooted (g : Facts K) (own : Sec K → Prop) (asked : Name → Prop) (same : K → Prop) : Prop where
  /-- The full link noted a root as one. Its chain ends there, whatever changes. -/
  recorded : ∀ s, same s.1 → own s → g.holds s.2.1 s.2.2 = true
  /-- `rooted` in `settle`. -/
  used : ∀ n, asked n → g.used (bytes n) = true

/-- **What the search is told covers what a full link sees.** -/
theorem covers {g : Facts K} {o : K → Object} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} {own : Sec K → Prop}
    {asked : Name → Prop} {there : K → Std.Usize → Prop} (listed : Listed g o wins same there)
    (stays : ∀ s, same s.1 → Stays (Root own asked g.owner wins) (Keeps o g.owner wins) s → there s.1 s.2.2)
    (sure : Sure g o wins same (Root own asked g.owner wins))
    (rooted : Rooted g own asked same) : Covers g (fun s => ¬same s.1) (Root own asked g.owner wins) (Keeps o g.owner wins) := by
  refine ⟨fun s there root => ?_,fun p s moved there stays keeps => ?_,fun p s from_ target here keeps => ?_⟩
  · rcases root with intrinsic | ⟨n,wanted,won,_⟩
    · exact .inl (rooted.recorded s (not_not.mp there) intrinsic)
    · exact .inr ⟨n,sure.defines n _ _ (not_not.mp there) won (rooted.used n wanted),rooted.used n wanted⟩
  · have there := not_not.mp there
    have sure_ := certain stays moved
    cases keeps with
    | own => exact absurd there moved
    | global row symbol outside won =>
      have used := sure.names _ _ _ _ sure_ row symbol outside
      exact ⟨_,sure.defines _ _ _ there won used,used⟩
    | group => exact absurd there moved
  · exact callers_listed listed (not_not.mp from_) (stays p (not_not.mp from_) here) (not_not.mp target) keeps

/-! The assumptions hold together for the two objects of `rescue.Example`: section 1 of object 1 refers to a name that object 0
defines, and object 1 has a section 2 in the same group. -/
namespace Example
open bald_elf_replace_imports_kept.rescue.Example (term)

def object (k : Nat) : Object where
  rows p := if k = 1 ∧ p = 1#usize then [⟨0#u64,0#u32,2#u32,0#i64⟩] else []
  symbols := [⟨0#u32,16#u8,0#u8,0#u32,0#u64,0#u64⟩]
  spelled _ := term
  groups := if k = 1 then [[1#usize,2#usize]] else []

def facts : Facts Nat := { rescue.Example.facts with
  refers := fun k a => if k = 1 ∧ a = 2#usize then [1#usize] else if k = 1 ∧ a = 1#usize then [2#usize] else [] }

def wins (n : Name) : Option (Nat × Std.Usize) := if n = term then some (0,0#usize) else none

theorem listed : Listed facts object wins (· < 2) (fun _ _ => True) where
  sections k p a _ _ h := by
    by_cases c : k = 1 ∧ p = 1#usize <;> simp [Object.targets,object,SectionTargets.targets,SectionTargets.Here,c] at h
  groups k l pair _ mem inside := by
    by_cases c : k = 1
    · simp [object,c] at mem
      subst mem c
      have : SectionTargets.ring [1#usize,2#usize] = [(1#usize,2#usize),(2#usize,1#usize)] := rfl
      rw [this] at inside
      rcases List.mem_pair.mp inside with rfl | rfl <;> simp [facts]
    · simp [object,c] at mem
  names k p i _ _ h := by
    have c : k = 1 ∧ p = 1#usize := by
      by_contra c
      simp [Object.targets,object,c] at h
    obtain ⟨rfl,rfl⟩ := c
    simp [facts,rescue.Example.facts,object,term,bytes,alloc.vec.Vec.deref]
  owned k n small _ := by
    simp only [facts,rescue.Example.facts]
    split <;> decide
  defines n j a k _ won _ _ := by
    unfold wins at won
    split at won
    · rename_i same
      simp at won
      simp [facts,rescue.Example.facts,← won.1,← won.2,same]
    · simp at won
  single k p row s a _ mem _ _ won := by
    have c : k = 1 := by
      by_contra c
      simp [object,c] at mem
    subst c
    simp [wins,object] at won

example : facts.Reaches (0,0#u32,0#usize) (1,1#u32,1#usize) :=
  callers_listed listed (p := (1,1#u32,1#usize)) (s := (0,0#u32,0#usize)) (by simp) trivial (by simp)
    (.global (o := object) (owner := facts.owner) (k := 1) (p := 1#usize) (row := ⟨0#u64,0#u32,2#u32,0#i64⟩) (by simp [object]) rfl
      (by simp [SectionTargets.Local]) (by simp [wins,object]))

/-- Now the patch lays out object 1, and its section 1 is a root. So the name counts as used. -/
def asked : Facts Nat := { facts with used := fun n => n.val = [102#u8] }

example : Covers asked (fun s => ¬s.1 = 0) (Root (· = (1,1#u32,1#usize)) (fun _ => False) asked.owner wins) (Keeps object asked.owner wins) := by
  refine covers (same := (· = 0)) (there := fun _ _ => True) ⟨?_,?_,?_,?_,?_,?_⟩ (fun _ _ _ => trivial) ⟨?_,?_⟩ ⟨?_,?_⟩
  · exact fun k p a same => listed.sections k p a (by omega)
  · exact fun k l pair same => listed.groups k l pair (by omega)
  · exact fun k p i same => listed.names k p i (by omega)
  · exact fun k n same => listed.owned k n (by omega)
  · exact fun n j a k same => listed.defines n j a k (by omega)
  · exact fun k p row s a same => listed.single k p row s a (by omega)
  · intro k p row s _ _ _ _
    simp [asked,object,term,bytes,alloc.vec.Vec.deref]
  · intro n j a _ won _
    unfold wins at won
    split at won
    · rename_i same
      simp at won
      simp [asked,facts,rescue.Example.facts,← won.1,← won.2,same]
    · simp at won
  · rintro s same rfl
    simp at same
  · exact fun _ h => h.elim
end Example

#print axioms callers_listed
#print axioms certain
#print axioms covers
end ListedCallers
