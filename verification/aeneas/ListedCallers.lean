import DroppedSection
import SectionTargets

/-! Going backwards from a section, the search comes to every section of an unchanged object that keeps it: `Covers.callers`.
Here that follows from what the objects say: the relocations of their sections, their symbols and their section groups. -/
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

/-- `Facts::of` and the list of the objects that name a name keep what they are told of the unchanged objects. -/
structure Listed (g : Facts K) (o : K → Object) (wins : Name → Option (K × Std.Usize)) (same : K → Prop) : Prop where
  sections : ∀ k p a, same k → .Section a ∈ (o k).targets p → p ∈ g.refers k a
  /-- As `group` tells it (`SectionTargets.group_exact`). -/
  groups : ∀ k l pair, same k → l ∈ (o k).groups → pair ∈ SectionTargets.ring l → pair.1 ∈ g.refers k pair.2
  names : ∀ k p i, same k → .Name i ∈ (o k).targets p →
    k ∈ g.naming (bytes ((o k).spelled i)) ∧ p ∈ g.calls k (bytes ((o k).spelled i))
  /-- If the search meets an object without an owner, it counts as incomplete, and the link runs in full. -/
  owned : ∀ k n, same k → k ∈ g.naming n → g.owner k ≠ core.num.U32.MAX
  /-- A definition that won is on the list of its section, if another object names it. -/
  defines : ∀ n j a k, same j → wins n = some (j,a) → k ≠ j → k ∈ g.naming (bytes n) → n ∈ g.defines j a
  /-- An object has one symbol for a global name. So if its own definition won, that is the one of the relocation. -/
  single : ∀ k p row s a, same k → row ∈ (o k).rows p → (o k).symbols[row.sym.val]? = some s → ¬SectionTargets.Local s →
    wins ((o k).spelled (UScalar.cast .Usize row.sym)) = some (k,a) → SectionTargets.Here s ∧ a = UScalar.cast .Usize s.shndx

private theorem back {g : Facts K} {o : K → Object} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} (listed : Listed g o wins same) {k p row s} (kept : same k)
    (row_ : row ∈ (o k).rows p) (symbol : (o k).symbols[row.sym.val]? = some s) (here : SectionTargets.Here s) :
    g.Reaches (k,g.owner k,UScalar.cast .Usize s.shndx) (k,g.owner k,p) := by
  by_cases self : s.shndx.val = p.val
  · have : UScalar.cast .Usize s.shndx = p := UScalar.eq_of_val_eq (by simpa using self)
    rw [this]; exact .refl
  · refine .single (List.mem_append_left _ (List.mem_map_of_mem (listed.sections k p _ kept ?_)))
    exact List.mem_flatMap.mpr ⟨row,row_,by simp [SectionTargets.targets,symbol,here,self]⟩

/-- **The search comes to every section that keeps another one.** -/
theorem callers_listed {g : Facts K} {o : K → Object} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} (listed : Listed g o wins same) {p s : Sec K}
    (from_ : same p.1) (target : same s.1) (keeps : Keeps o g.owner wins p s) : g.Reaches s p := by
  cases keeps with
  | own row symbol _ here => exact back listed from_ row symbol here
  | @global k p row s j dest mem symbol outside won =>
    by_cases one : k = j
    · subst one
      obtain ⟨here,rfl⟩ := listed.single k p row s dest from_ mem symbol outside won
      exact back listed from_ mem symbol here
    · have told : Target.Name (UScalar.cast .Usize row.sym) ∈ (o k).targets p :=
        List.mem_flatMap.mpr ⟨row,mem,by simp [SectionTargets.targets,symbol,outside]⟩
      obtain ⟨naming,calls⟩ := listed.names k p _ from_ told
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

/-- So of the three premises of `Covers` two are left. -/
theorem covers {g : Facts K} {o : K → Object} {wins : Name → Option (K × Std.Usize)} {same : K → Prop} (listed : Listed g o wins same)
    {root : Sec K → Prop} {refers : Sec K → Sec K → Prop}
    (roots : ∀ s, same s.1 → root s → g.holds s.2.1 s.2.2 = true ∨ g.Wanted s)
    (used : ∀ p s, ¬same p.1 → same s.1 → refers p s → g.Wanted s)
    (known : ∀ p s, same p.1 → same s.1 → refers p s → Keeps o g.owner wins p s) : Covers g (fun s => ¬same s.1) root refers :=
  ⟨fun s there => roots s (not_not.mp there),fun p s moved there => used p s moved (not_not.mp there),fun p s from_ target edge =>
    callers_listed listed (not_not.mp from_) (not_not.mp target) (known p s (not_not.mp from_) (not_not.mp target) edge)⟩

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

theorem listed : Listed facts object wins (· < 2) where
  sections k p a _ h := by
    by_cases c : k = 1 ∧ p = 1#usize <;> simp [Object.targets,object,SectionTargets.targets,SectionTargets.Here,c] at h
  groups k l pair _ mem inside := by
    by_cases c : k = 1
    · simp [object,c] at mem
      subst mem c
      have : SectionTargets.ring [1#usize,2#usize] = [(1#usize,2#usize),(2#usize,1#usize)] := rfl
      rw [this] at inside
      rcases List.mem_pair.mp inside with rfl | rfl <;> simp [facts]
    · simp [object,c] at mem
  names k p i _ h := by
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
  callers_listed listed (p := (1,1#u32,1#usize)) (s := (0,0#u32,0#usize)) (by simp) (by simp)
    (.global (o := object) (owner := facts.owner) (k := 1) (p := 1#usize) (row := ⟨0#u64,0#u32,2#u32,0#i64⟩) (by simp [object]) rfl
      (by simp [SectionTargets.Local]) (by simp [wins,object]))
end Example

#print axioms callers_listed
#print axioms covers
end ListedCallers
