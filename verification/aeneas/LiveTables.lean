import BaldStages
import Mathlib.Logic.Relation

/-! Stage 82, from what Bald's tables hold to its claim. The drain marks what the roots
reach (Drain, UnwindPass). This part says which roots and edges make that the right set, so
it names what is left to prove about each function that fills a table. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- A section by its file and number. -/
abbrev Place := Nat × Nat

/-- What the drain marks. -/
def Marked (roots : Set Place) (edges : Place → Place → Prop) (n : Place) : Prop :=
  ∃ r ∈ roots, Relation.ReflTransGen edges r n

/-- The section exists. The numbers of COMMON symbols come after the sections of their file. -/
def Real (us : List (Parsed σ)) (n : Place) : Prop :=
  ∃ u, us[n.1]? = some u ∧ n.2 < u.file.sections.val.length

/-- No unwind record has this number. -/
def Ordinary (ps : List Part) (id : Nat) : Prop := ∀ p ∈ ps, p.block.id = id → p.block.unwind = false

/-- The tables of one link. The first two fields are about sections that the reference keeps,
and the next two about those that only Bald keeps. -/
structure Tables (d : Demand) (us : List (Parsed σ)) (m : Match) (opt : LinkOptions) (i : Input) (ps : List Part)
    (start : Defn) (roots : Set Place) (edges : Place → Place → Prop) : Prop where
  /-- From the entry point, -u, retained sections and __start_x. -/
  rooted : ∀ n, Real us n → Ordinary ps (m.section n.1 n.2) →
    m.section n.1 n.2 ∈ (Broken.rooted d.request.gc opt i ps start).roots → n ∈ roots
  /-- From relocations, COMDAT groups and SHF_LINK_ORDER. -/
  followed : ∀ x n, Real us n → Ordinary ps (m.section n.1 n.2) →
    (x,m.section n.1 n.2) ∈ LinkPlan.edges (Broken.rooted d.request.gc opt i ps start) (winners i).find →
      ∃ a, Real us a ∧ Ordinary ps x ∧ x = m.section a.1 a.2 ∧ edges a n
  roots_kept : ∀ ms, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms → ∀ n ∈ roots,
    Spared.Keeps (d.request.regular ++ ms) i ps (alive d.request.gc opt i ps start) (m.section n.1 n.2)
  edges_kept : ∀ a n, edges a n → Spared.Next i ps (m.section a.1 a.2) (m.section n.1 n.2)

/-- The sweep drops a section exactly if its group lost, or if it can be collected and has no mark. -/
def Swept (dropped collectable : Place → Prop) (marked : Place → Prop) (us : List (Parsed σ))
    (live : Nat → Nat → Bool) : Prop :=
  ∀ n, live n.1 n.2 = true ↔ ¬Real us n ∨ (¬dropped n ∧ (collectable n → marked n))

theorem live_of_tables {d : Demand} {us : List (Parsed σ)} {m : Match} {opt : LinkOptions} {i : Input} {ps : List Part}
    {roots : Defn → Set Place} {edges : Defn → Place → Place → Prop} {dropped collectable : Place → Prop} {live : Nat → Nat → Bool}
    (gc : d.request.gc = true)
    (tables : ∀ start, (winners i).find (key opt.start.bytes) = some start → Tables d us m opt i ps start (roots start) (edges start))
    (swept : ∀ start, (winners i).find (key opt.start.bytes) = some start →
      Swept dropped collectable (Marked (roots start) (edges start)) us live)
    (groups : ∀ n, Real us n → (dropped n ↔ m.section n.1 n.2 ∈ discarded i))
    (loaded : ∀ p ∈ ps, p.block.unwind = false → ∀ n, Real us n → p.block.id = m.section n.1 n.2 → collectable n)
    (single : ∀ p ∈ ps, ∀ q ∈ ps, p.block.id = q.block.id → p.block.unwind = q.block.unwind) :
    Live d us opt m live i ps := by
  constructor
  · intro start found p mem code file sec _ same
    unfold alive keptBy at mem
    obtain ⟨mem,reached⟩ := List.mem_filter.mp mem
    obtain ⟨mem,chosen⟩ := List.mem_filter.mp mem
    have ordinary : Ordinary ps (m.section file sec) := fun q hq e => (single q hq p mem (e.trans same.symm)).trans code
    refine (swept start found (file,sec)).mpr ?_
    by_cases real : Real us (file,sec)
    · refine .inr ⟨fun lost => ?_,fun _ => ?_⟩
      · have kept := (of_decide_eq_true chosen).2.1
        exact kept (show p.block.id ∈ _ from same ▸ (groups _ real).mp lost)
      · have path : Reach (Broken.rooted d.request.gc opt i ps start).roots
            (LinkPlan.edges (Broken.rooted d.request.gc opt i ps start) (winners i).find) p.block.id := by
          simpa [reachable,Broken.rooted,gc,live_exact] using reached
        have all : ∀ n, Real us n → Ordinary ps (m.section n.1 n.2) → p.block.id = m.section n.1 n.2 →
            Marked (roots start) (edges start) n := by
          clear chosen reached same ordinary real code mem
          generalize p.block.id = id at path ⊢
          induction path with
          | root r => exact fun n real plain e => ⟨n,(tables start found).rooted n real plain (e ▸ r),.refl⟩
          | step _ edge ih =>
            intro n real plain e
            obtain ⟨a,there,source,is,follows⟩ := (tables start found).followed _ n real plain (e ▸ edge)
            obtain ⟨r,root,path⟩ := ih a there (is ▸ source) is
            exact ⟨r,root,path.tail follows⟩
        exact all (file,sec) real ordinary same
    · exact .inl real
  · intro _ start found ms members p mem code file sec u here inside same alive_
    have real : Real us (file,sec) := ⟨u,here,inside⟩
    obtain ⟨-,marked⟩ := ((swept start found (file,sec)).mp alive_).resolve_left (fun no => no real)
    obtain ⟨r,root,path⟩ := marked (loaded p mem code _ real same)
    have all : ∀ n, Relation.ReflTransGen (edges start) r n →
        Spared.Keeps (d.request.regular ++ ms) i ps (alive d.request.gc opt i ps start) (m.section n.1 n.2) := by
      intro n path
      induction path with
      | refl => exact (tables start found).roots_kept ms members r root
      | tail _ edge ih => exact .next ih ((tables start found).edges_kept _ _ edge)
    exact same ▸ all (file,sec) path

/-- Without --gc-sections only the sections of lost groups go. -/
theorem live_of_groups {d : Demand} {us : List (Parsed σ)} {m : Match} {opt : LinkOptions} {i : Input} {ps : List Part}
    {dropped : Place → Prop} {live : Nat → Nat → Bool} (gc : d.request.gc = false)
    (swept : ∀ n, live n.1 n.2 = true ↔ ¬Real us n ∨ ¬dropped n)
    (groups : ∀ n, Real us n → (dropped n ↔ m.section n.1 n.2 ∈ discarded i)) : Live d us opt m live i ps := by
  constructor
  · intro start _ p mem _ file sec _ same
    unfold alive keptBy at mem
    have chosen := (List.mem_filter.mp (List.mem_filter.mp mem).1).2
    refine (swept (file,sec)).mpr ?_
    by_cases real : Real us (file,sec)
    · refine .inr fun lost => ?_
      have kept := (of_decide_eq_true chosen).2.1
      exact kept (show p.block.id ∈ _ from same ▸ (groups _ real).mp lost)
    · exact .inl real
  · intro on
    rw [gc] at on
    cases on

#print axioms live_of_tables
#print axioms live_of_groups
end BaldStage
