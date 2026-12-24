import BaldStages
import Mathlib.Logic.Relation

/-! Stage 82, from what Bald's tables hold to its claim. The drain marks what the roots
reach (Drain, UnwindPass). This part says which roots and edges make that the right set, so
it names what is left to prove about each function that fills a table.

That the drain marks what the roots reach also assumes that the shipped threads take the steps of the
models in GroupThreads and Drain. No theorem says so. Stream 10 in clanker-docs/lean-linker-roadmap.md
lists this under section GC. -/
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
    (groups : ∀ n, Real us n → (∃ p ∈ ps, p.block.id = m.section n.1 n.2) → dropped n → Lost i ps (m.section n.1 n.2))
    (loaded : ∀ p ∈ ps, p.block.unwind = false → ∀ n, Real us n → p.block.id = m.section n.1 n.2 → collectable n)
    (single : ∀ p ∈ ps, ∀ q ∈ ps, p.block.id = q.block.id → p.block.unwind = q.block.unwind) :
    Live d us opt m live i ps := by
  constructor
  · intro start found p mem code safe file sec _ same
    unfold alive keptBy at mem
    obtain ⟨mem,reached⟩ := List.mem_filter.mp mem
    obtain ⟨mem,chosen⟩ := List.mem_filter.mp mem
    have ordinary : Ordinary ps (m.section file sec) := fun q hq e => (single q hq p mem (e.trans same.symm)).trans code
    refine (swept start found (file,sec)).mpr ?_
    by_cases real : Real us (file,sec)
    · refine .inr ⟨fun lost => safe (same ▸ groups _ real ⟨p,mem,same⟩ lost),fun _ => ?_⟩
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
    (groups : ∀ n, Real us n → (∃ p ∈ ps, p.block.id = m.section n.1 n.2) → dropped n → Lost i ps (m.section n.1 n.2)) : Live d us opt m live i ps := by
  constructor
  · intro _ _ p mem _ safe file sec _ same
    have mem : p ∈ ps := by
      unfold alive keptBy at mem
      exact List.mem_of_mem_filter (List.mem_of_mem_filter mem)
    refine (swept (file,sec)).mpr ?_
    by_cases real : Real us (file,sec)
    · exact .inr fun lost => safe (same ▸ groups _ real ⟨p,mem,same⟩ lost)
    · exact .inl real
  · intro on
    rw [gc] at on
    cases on

/-- What a second marking adds: it starts at its roots and visits only sections without a mark. -/
def Resumed (marks : Set Place) (roots : Set Place) (edges : Place → Place → Prop) (n : Place) : Prop :=
  n ∈ marks ∨ ∃ r ∈ roots, Relation.ReflTransGen (fun a b => edges a b ∧ b ∉ marks) r n

/-- Bald can mark before all names are bound, and add the late roots afterwards. If both see the same
edges, that marks what one marking from all roots does. -/
theorem resumed_exact (early late : Set Place) (edges : Place → Place → Prop) (n : Place) :
    Resumed {n | Marked early edges n} late edges n ↔ Marked (early ∪ late) edges n := by
  constructor
  · rintro (⟨r,root,path⟩ | ⟨r,root,path⟩)
    · exact ⟨r,.inl root,path⟩
    · exact ⟨r,.inr root,path.lift id fun _ _ step => step.1⟩
  · rintro ⟨r,root | root,path⟩
    · exact .inl ⟨r,root,path⟩
    · induction path with
      | refl => exact .inr ⟨r,root,.refl⟩
      | @tail a b _ step ih =>
        by_cases seen : Marked early edges b
        · exact .inl seen
        · rcases ih with ⟨q,start,path⟩ | ⟨q,start,path⟩
          · exact .inl ⟨q,start,path.tail step⟩
          · exact .inr ⟨q,start,path.tail ⟨step,seen⟩⟩

#print axioms resumed_exact
#print axioms live_of_tables
#print axioms live_of_groups
end BaldStage
