import SeedNames
import ScanLate

/-! The table of names before the scan. It has the definitions of the named files that come before every member with the name (`toldOf`), as the replay asks (`Named`), and its
bytes are the strongest of the definitions that the files put into it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Defn Demand Served Offers Lazy Provides Shelf Place Early Answers)
namespace SeedTable
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun (Archives Seated Built Name wide)
open ScanAsks (Named)
open SeedNeeds (level strongest)
open SeedNames (Row)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h
variable {a : Archives} {start reg : List Object} {us : List (List Shelf)} {place : Object → Place}

/-- The file has its definition of the name before all archives with it. -/
def Before (start : List Object) (us : List (List Shelf)) (place : Object → Place) (g : Object) (k : Nat) : Prop := g ∈ start ∨ ∀ y, Lazy us y → Provides k y → (place g).Lt (place y)

open Classical in
/-- A named file with the definitions that the table has of it. -/
noncomputable def cut (start : List Object) (us : List (List Shelf)) (place : Object → Place) (g : Object) : Object := { g with defs := g.defs.filter fun x => decide (Before start us place g x.key) }

/-- The named files as the table has them. -/
noncomputable def toldOf (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) : List Object := reg.map (cut start us place)

theorem cut_mem {g : Object} {x : Defn} : x ∈ (cut start us place g).defs ↔ x ∈ g.defs ∧ Before start us place g x.key := by simp [cut]

/-- **This is the table that the replay asks for.** -/
theorem named_exact (first : ∀ g ∈ start, g ∈ reg) (apart : ∀ g ∈ reg, ∀ y, Lazy us y → g.fileSlot ≠ y.fileSlot) : Named a start reg us place (toldOf start reg us place) where
  sound d plain _ := by
    rintro ⟨o,ho,x,hx,answers⟩
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ho
    obtain ⟨mx,before⟩ := cut_mem.mp hx
    refine ⟨g,mg,⟨x,mx,answers⟩,before.imp_right fun all y z offer => all y z ?_⟩
    rw [answers.1]
    exact (ScanLate.offers_ plain).mp offer
  start_ g mg d _ := by
    rintro ⟨x,mx,answers⟩
    exact ⟨_,List.mem_map_of_mem (first g mg),x,cut_mem.mpr ⟨mx,.inl mg⟩,answers⟩
  apart o ho z := by
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ho
    exact apart g mg _ z rfl

private theorem most {l : List Nat} {n : Nat} (pos : 0 < n) : n ≤ l.foldr max 0 ↔ ∃ x ∈ l, n ≤ x := by
  induction l with
  | nil => simp; omega
  | cons a l ih => simp only [List.foldr_cons,List.mem_cons,exists_eq_or_imp,← ih]; omega

/-- Lists with the same numbers have the same greatest one. -/
theorem same_most {l m : List Nat} (h : ∀ n, 0 < n → (n ∈ l ↔ n ∈ m)) : l.foldr max 0 = m.foldr max 0 := by
  have half : ∀ {l m : List Nat}, (∀ n, 0 < n → n ∈ l → n ∈ m) → l.foldr max 0 ≤ m.foldr max 0 := by
    intro l m h
    by_cases pos : 0 < l.foldr max 0
    · obtain ⟨x,mx,le⟩ := (most pos).mp (Nat.le_refl _)
      exact Nat.le_trans le ((most (Nat.lt_of_lt_of_le pos le)).mpr ⟨x,h x (Nat.lt_of_lt_of_le pos le) mx,Nat.le_refl _⟩)
    · omega
  exact Nat.le_antisymm (half fun n pos => (h n pos).mp) (half fun n pos => (h n pos).mpr)

/-- The number of a definition's strength in the table. -/
def strong : bald_resolve_lazy_table.Definition → Nat | .None => 0 | .Weak => 1 | .Common => 2 | .Real => 3

/-- What a named file puts into the table: its definitions of the names that no member before it has. -/
def Raises (a : Archives) (start : List Object) (us : List (List Shelf)) (place : Object → Place) (g : Object) (rows : List Row) : Prop :=
  ∀ k e d, a.entry k = some e → ((∃ r ∈ rows, r.1 = e ∧ r.2.1 = d) ↔ (∃ x ∈ g.defs, x.key = k ∧ level x = strong d) ∧ Before start us place g k)

open Classical in
/-- **The strongest definition that the files put into the table is the strongest that it should have.** `files` has each named file with what it puts there. -/
theorem told_strongest {files : List (Object × List Row)} (all : files.map Prod.fst = reg) (raises : ∀ f ∈ files, Raises a start us place f.1 f.2) {k : Nat} {e : Name} (entry : a.entry k = some e) :
    strongest (toldOf start reg us place) k = (((files.flatMap Prod.snd).filter fun r => decide (r.1 = e)).map fun r => strong r.2.1).foldr max 0 := by
  unfold strongest
  refine same_most fun n pos => ?_
  simp only [List.mem_map,List.mem_filter,List.mem_flatMap,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨⟨o,ho,mx⟩,rfl⟩,rfl⟩
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ho
    obtain ⟨mx,before⟩ := cut_mem.mp mx
    rw [← all] at mg
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mg
    obtain ⟨d,hd⟩ : ∃ d, strong d = level x := by
      unfold level
      split
      · exact ⟨.Common,rfl⟩
      · split
        · exact ⟨.Weak,rfl⟩
        · exact ⟨.Real,rfl⟩
    obtain ⟨r,mr,he,hs⟩ := (raises f mf _ e d entry).mpr ⟨⟨x,mx,rfl,hd.symm⟩,before⟩
    exact ⟨r,⟨⟨f,mf,mr⟩,he⟩,by rw [hs,hd]⟩
  · rintro ⟨r,⟨⟨f,mf,mr⟩,he⟩,rfl⟩
    obtain ⟨⟨x,mx,hk,hl⟩,before⟩ := (raises f mf k e r.2.1 entry).mp ⟨r,mr,he,rfl⟩
    exact ⟨x,⟨⟨cut start us place f.1,List.mem_map_of_mem (all ▸ List.mem_map_of_mem mf),cut_mem.mpr ⟨mx,hk ▸ before⟩⟩,hk⟩,hl⟩

section
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)

omit [Foreign σ] [Calls σ] in
/-- `as_match` reads the byte of the name and its first member. -/
theorem match_exact {t : bald_resolve_lazy_table.LazyTable} {e : Name} {one} (has : ProviderPick.stored t e = some one) (some_ : 0 < ProviderPick.label e) {p}
    (byte : t.slots.states.val[ProviderPick.label e - 1]? = some p) : e.as_match t = ok ⟨p.regular,one.any_member⟩ := by
  obtain ⟨i,at_,read⟩ := ProviderPick.stored_exact has some_
  have ei : i.val = ProviderPick.label e - 1 := by
    obtain ⟨k,first,ek⟩ := ProviderPick.key_exact e
    obtain ⟨j,sub,wrap,ej⟩ := Straight.minusSize k 1#usize (by rw [ek]; exact some_)
    have : e.ordinal.index = ok j := by
      first | exact (Straight.pass first _).trans sub | exact (Straight.pass first _).trans (congrArg ok wrap)
    cases ok_inj (at_.symm.trans this)
    rw [← ek]; exact ej
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp (ei ▸ byte)
  obtain ⟨x,look,ex⟩ := Straight.result (alloc.vec.Vec.index_usize_spec t.slots.states i lt)
  rw [is] at ex
  subst ex
  have state : e.state t = ok x.regular := (Straight.pass at_ _).trans (Straight.pass look _)
  have first : e.first_member t = ok one.any_member := (Straight.pass at_ _).trans (Straight.pass read _)
  exact (Straight.pass state _).trans (Straight.pass first _)

/-- **What an object puts into the table**: each of its definitions of a name that no member before it has, as strong as it is. -/
theorem object_raises {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {par} {t : bald_resolve_lazy_table.LazyTable} {keys : SeedRows.Keys}
    {num : List Std.U8 → Nat} {obj : ObjectFile (σ := σ)} (known : SeedRows.Object_ keys obj) (unversioned : obj.versioned_globals = false) (finds : SeedNames.Finds a t keys num obj)
    (one : ∀ k l e, a.entry k = some e → a.entry l = some e → k = l) {file : Std.Usize} {seed seed' : SeedRows.Seed} (empty : seed.definitions.val = [])
    (run : bald_resolve_extract_seed_inputs.collect_object_seed (σ := σ) false names par keys file obj t rename false seed = ok seed')
    {g : Object} (here : a.file file.val = some g) (out : g ∉ start) (seated : Seated a us place) (built : Built a t)
    (gives : ∀ k e one, a.entry k = some e → ProviderPick.stored t e = some one → DrainRun.Gives a k (ProviderPick.number one.any_member))
    (bytes : ∀ k e, a.entry k = some e → ∃ p, t.slots.states.val[ProviderPick.label e - 1]? = some p)
    (defs : ∀ k d, (∃ n, SeedNames.DefinesAs obj keys n d ∧ num n = k) ↔ ∃ x ∈ g.defs, x.key = k ∧ level x = strong d) :
    ∃ rows : List Row, seed'.definitions.val = rows.map (·.2.2) ∧
      (∀ r ∈ rows, ∃ found, r.1.as_match t = ok found ∧ bald_resolve_extract_seed_inputs.DefinitionSeed.new found r.2.1 = ok r.2.2) ∧ Raises a start us place g rows := by
  obtain ⟨rows,is,made,which⟩ := SeedNames.raises_exact known unversioned finds one empty run
  refine ⟨rows,is,made,fun k e d entry => ?_⟩
  obtain ⟨some_,md,has,_⟩ := built.listed k e entry
  obtain ⟨p,byte⟩ := bytes k e entry
  obtain ⟨m,index,em⟩ := ProviderPick.index_exact md.any_member
  rw [which entry (match_exact has some_ byte) index d,defs,em]
  refine and_congr Iff.rfl ⟨fun lt => .inr fun y z has_ => ?_,fun before => ?_⟩
  · obtain ⟨j,hj⟩ := (seated.members y).mp z
    have le := built.least k e md entry has j ⟨y,hj,has_⟩
    exact (seated.index _ _ _ _ here (built.sub _ _ hj)).mp (by omega)
  · obtain ⟨y,hy,has_⟩ := gives k e md entry has
    exact (seated.index _ _ _ _ here (built.sub _ _ hy)).mpr (before.resolve_left out y ((seated.members y).mpr ⟨_,hy⟩) has_)
end

#print axioms named_exact
#print axioms told_strongest
#print axioms object_raises
end SeedTable
