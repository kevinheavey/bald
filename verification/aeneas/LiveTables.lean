import BaldStages
import LinkReferenceNamedLive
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

/-- A section that the reference keeps for itself: for the entry point, for -u, because of SHF_GNU_RETAIN or its name, or because a name like
`__start_x` was asked for on the command line. -/
inductive First (opt : LinkOptions) (i : Input) (start : Defn) (es : List SectionBounds.Edge) (p : Part) : Prop
  | entry : p.block.id = start.sectionId → First opt i start es p
  | forced {n d} : n ∈ opt.forced → oracle i (key n.bytes) = some d → p.block.id = d.sectionId → First opt i start es p
  | retained : p.block.retain = true → First opt i start es p
  | named {e} : e ∈ es → e.forced opt = true → p.block.id ∈ e.ids → First opt i start es p

/-- What the tables of one link hold at least, for the sections that the reference keeps. `es` are the names like `__start_x` that the reference defines. -/
structure Tables (d : Demand) (us : List (Parsed σ)) (m : Match) (opt : LinkOptions) (i : Input) (ps : List Part)
    (start : Defn) (es : List SectionBounds.Edge) (roots : Set Place) (edges : Place → Place → Prop) : Prop where
  rooted : ∀ p ∈ ps, p.block.unwind = false → ¬Lost i ps p.block.id → belongs (Broken.rooted d.request.gc opt i ps start) p.block = true →
    First opt i start es p → ∀ n, Real us n → p.block.id = m.section n.1 n.2 → n ∈ roots
  /-- From code that uses __start_x. -/
  bounds : ∀ q ∈ ps, ∀ p ∈ ps, q.block.unwind = false → p.block.unwind = false → ¬Lost i ps p.block.id →
    belongs (Broken.rooted d.request.gc opt i ps start) q.block = true → belongs (Broken.rooted d.request.gc opt i ps start) p.block = true →
    ∀ e ∈ es, e.use q.block = true → p.block.id ∈ e.ids →
      ∀ n, Real us n → p.block.id = m.section n.1 n.2 → n ∈ roots ∨ ∃ a, Real us a ∧ q.block.id = m.section a.1 a.2 ∧ Relation.ReflTransGen edges a n
  /-- From relocations, COMDAT groups and SHF_LINK_ORDER. -/
  followed : ∀ q ∈ ps, ∀ p ∈ ps, q.block.unwind = false → p.block.unwind = false → ¬Lost i ps p.block.id →
    belongs (Broken.rooted d.request.gc opt i ps start) q.block = true → belongs (Broken.rooted d.request.gc opt i ps start) p.block = true →
    (q.block.id,p.block.id) ∈ LinkPlan.edges (Broken.rooted d.request.gc opt i ps start) (winners i).find →
      ∀ n, Real us n → p.block.id = m.section n.1 n.2 → ∃ a, Real us a ∧ q.block.id = m.section a.1 a.2 ∧ Relation.ReflTransGen edges a n

/-- What the sweep drops: a section whose group lost, one that can be collected and has no mark, and one that describes a dropped one
(SHF_LINK_ORDER), even with a mark. `owner n o` says that `n` describes `o`. -/
inductive Dead (dropped collectable marked : Place → Prop) (owner : Place → Place → Prop) : Place → Prop
  | lost {n} : dropped n → Dead dropped collectable marked owner n
  | unmarked {n} : collectable n → ¬marked n → Dead dropped collectable marked owner n
  | follower {n o} : owner n o → Dead dropped collectable marked owner o → Dead dropped collectable marked owner n

/-- The sweep keeps exactly the others among these sections, and it knows no COMMON symbols. -/
structure Swept (these dead : Place → Prop) (us : List (Parsed σ)) (live : Nat → Nat → Bool) : Prop where
  kept : ∀ n, these n → (live n.1 n.2 = true ↔ ¬dead n)
  beyond : ∀ n, ¬Real us n → live n.1 n.2 = true

/-- Unwind records take no part in groups, have no followers, use no name like `__start_x`, and all their relocations are fields. -/
structure Sole (es : List SectionBounds.Edge) (ps : List Part) : Prop where
  bounds : ∀ p ∈ ps, p.block.unwind = true → ∀ e ∈ es, e.use p.block = false
  markers : ∀ p ∈ ps, p.block.unwind = true → p.block.markers = []
  groups : ∀ p ∈ ps, p.block.unwind = true → ∀ g ∈ p.block.object.sectionGroups, p.block.id ∉ g.sections
  owners : ∀ p ∈ ps, p.block.unwind = true → ∀ q ∈ ps, q.block.linkOrder ≠ some p.block.id

variable {gc : Bool} {opt : LinkOptions} {i : Input} {ps : List Part} {start : Defn}

private theorem twin_part (ids : (ps.map (·.block.id)).Nodup) {p q : Part} (mp : p ∈ ps) (mq : q ∈ ps) (same : p.block.id = q.block.id) : p = q :=
  (List.nodup_map_iff_inj_on (List.Nodup.of_map _ ids)).mp ids p mp q mq same

/-- What the reference keeps is not lost: the owner of a kept follower is kept, and so on up to a section of a group that won. -/
theorem kept_whole (ids : (ps.map (·.block.id)).Nodup) (owners : Owned gc opt i ps start) {id : Nat} (lost : Lost i ps id) :
    ∀ q ∈ alive gc opt i ps start, q.block.id ≠ id := by
  induction lost with
  | group gone =>
    intro q mem same
    have := (List.mem_filter.mp (List.mem_filter.mp mem).1).2
    simp only [Function.comp_apply,belongs,decide_eq_true_eq] at this
    exact this.2.1 (same ▸ gone)
  | @follower p id mp link _ ih =>
    intro q mem same
    obtain rfl := twin_part ids (List.mem_filter.mp (List.mem_filter.mp mem).1).1 mp same
    obtain ⟨o,mo,is⟩ := owners q mem id link
    exact ih o mo is
  | @orphan p id mp link away =>
    intro q mem same
    obtain rfl := twin_part ids (List.mem_filter.mp (List.mem_filter.mp mem).1).1 mp same
    obtain ⟨o,mo,is⟩ := owners q mem id link
    exact away o (List.mem_filter.mp (List.mem_filter.mp mo).1).1 is

/-- The reference refuses any other link (`selectParts`). So a stage that has the reference's program also has this. -/
theorem owned_of_select {mode : ReadMode} {xs : List Absolute} {j : Job} (ok : selectParts gc opt mode i ps xs = .ok j)
    (found : (winners i).find (key opt.start.bytes) = some start) : Owned gc opt i ps start := by
  unfold selectParts at ok
  dsimp only at ok
  rw [found] at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,ready,_⟩ := bind_read ok
  have ready := checked ready
  simp only [Bool.and_eq_true] at ready
  have each := List.all_eq_true.mp ready.2
  intro p mem id link
  have := each p mem
  simp only [Bool.and_eq_true] at this
  have owner := this.1.1
  rw [link] at owner
  simp only [Option.all_some,List.contains_iff_mem,List.mem_map] at owner
  obtain ⟨b,mb,rfl⟩ := owner
  obtain ⟨mb,reached⟩ := List.mem_filter.mp mb
  obtain ⟨mb,chosen⟩ := List.mem_filter.mp mb
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from mb)
  exact ⟨q,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mq,chosen⟩,reached⟩,rfl⟩

/-- Every step of the marking to a section that is no unwind record comes from another kept one. -/
private theorem source_kept (ids : (ps.map (·.block.id)).Nodup) (owned : ∀ p ∈ ps, ∀ a ∈ p.block.sites, a.owner = p.block.id)
    {es : List SectionBounds.Edge} (lone : Sole es ps) (owners : Owned gc opt i ps start) {x y : Nat} (reached : Reach (Broken.rooted gc opt i ps start).roots
      (LinkPlan.edges (Broken.rooted gc opt i ps start) (winners i).find) x)
    (edge : (x,y) ∈ LinkPlan.edges (Broken.rooted gc opt i ps start) (winners i).find) {p : Part} (mem : p ∈ alive gc opt i ps start)
    (code : p.block.unwind = false) (is : p.block.id = y) : ∃ q ∈ alive gc opt i ps start, q.block.unwind = false ∧ q.block.id = x := by
  have there {q : Part} (h : q ∈ alive gc opt i ps start) : q ∈ ps := (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have part {b : Block} (mem : b ∈ selected (Broken.rooted gc opt i ps start)) :
      ∃ q ∈ ps, q.block = b ∧ (b.id = x → q ∈ alive gc opt i ps start) := by
    obtain ⟨mem,chosen⟩ := List.mem_filter.mp mem
    obtain ⟨q,here,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from mem)
    refine ⟨q,here,rfl,fun same => List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨here,chosen⟩,?_⟩⟩
    simp only [Function.comp_apply,reachable,Bool.or_eq_true,List.contains_iff_mem,live_exact,same]
    exact .inr reached
  rcases List.mem_append.mp edge with edge | edge
  · obtain ⟨b,mb,edge⟩ := List.mem_flatMap.mp edge
    obtain ⟨q,here,rfl,keeps⟩ := part mb
    obtain ⟨a,site,edge⟩ := List.mem_filterMap.mp edge
    obtain ⟨d,_,edge⟩ := Option.bind_eq_some_iff.mp edge
    have edge : q.block.edge a d = (x,y) := Option.some.inj edge
    have owner := owned q here a site
    unfold Block.edge at edge
    split at edge
    · rename_i unwind
      simp only [Prod.mk.injEq] at edge
      obtain rfl := twin_part ids here (there mem) (owner.symm.trans (edge.2.trans is.symm))
      rw [code] at unwind
      cases unwind
    · rename_i plain
      simp only [Prod.mk.injEq] at edge
      have same := owner.symm.trans edge.1
      exact ⟨q,keeps same,by simpa using plain,same⟩
  rcases List.mem_append.mp edge with edge | edge
  · obtain ⟨b,mb,k,mk,_,_,same,_⟩ := marker_edge.mp edge
    obtain ⟨q,here,rfl,keeps⟩ := part mb
    refine ⟨q,keeps same,?_,same⟩
    cases h : q.block.unwind with
    | false => rfl
    | true => rw [lone.markers q here h] at mk; cases mk
  rcases List.mem_append.mp edge with edge | edge
  · obtain ⟨b,mb,g,mg,inside,same,_⟩ := group_edge.mp edge
    obtain ⟨q,here,rfl,keeps⟩ := part mb
    refine ⟨q,keeps same,?_,same⟩
    cases h : q.block.unwind with
    | false => rfl
    | true => exact absurd inside (lone.groups q here h g mg)
  · obtain ⟨b,mb,link,same⟩ := ordered_edge.mp edge
    obtain ⟨q,here,rfl,_⟩ := part mb
    obtain rfl := twin_part ids here (there mem) (same.trans is.symm)
    obtain ⟨o,mo,eq⟩ := owners q mem x link
    refine ⟨o,mo,?_,eq⟩
    cases h : o.block.unwind with
    | false => rfl
    | true => exact absurd (eq ▸ link) (lone.owners o (there mo) h q here)

theorem live_of_tables {d : Demand} {us : List (Parsed σ)} {m : Match}
    {es : List SectionBounds.Edge} {roots : Defn → Set Place} {edges : Defn → Place → Place → Prop} {these dropped collectable : Place → Prop} {owner : Place → Place → Prop}
    {live : Nat → Nat → Bool} (on : d.request.gc = true)
    (tables : ∀ start, (winners i).find (key opt.start.bytes) = some start → Tables d us m opt i ps start es (roots start) (edges start))
    (reasons : ∀ start, (winners i).find (key opt.start.bytes) = some start → ∀ x,
      Reach (Broken.rooted true opt i ps start).roots (LinkPlan.edges (Broken.rooted true opt i ps start) (oracle i)) x ↔
        Named.Reason opt (Broken.rooted true opt i ps start) start es x)
    (extra : ∀ start, (winners i).find (key opt.start.bytes) = some start → ∀ ms,
      archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms → ∀ p ∈ ps, p.block.unwind = false → ∀ n, Real us n →
        p.block.id = m.section n.1 n.2 → Marked (roots start) (edges start) n →
          Spared.Keeps (d.request.regular ++ ms) i ps (Spared.words opt) (alive d.request.gc opt i ps start) p.block.id)
    (swept : ∀ start, (winners i).find (key opt.start.bytes) = some start →
      Swept these (Dead dropped collectable (Marked (roots start) (edges start)) owner) us live)
    (parts : ∀ p ∈ ps, p.block.unwind = false → ∀ n, Real us n → p.block.id = m.section n.1 n.2 → these n)
    (described : ∀ p ∈ ps, ∀ n o, owner n o → Real us n → p.block.id = m.section n.1 n.2 → Real us o ∧ p.block.linkOrder = some (m.section o.1 o.2))
    (groups : ∀ n, Real us n → (∃ p ∈ ps, p.block.id = m.section n.1 n.2) → dropped n → Lost i ps (m.section n.1 n.2))
    (loaded : ∀ p ∈ ps, p.block.unwind = false → ∀ n, Real us n → p.block.id = m.section n.1 n.2 → collectable n)
    (ids : (ps.map (·.block.id)).Nodup) (owned : ∀ p ∈ ps, ∀ a ∈ p.block.sites, a.owner = p.block.id) (lone : Sole es ps) :
    Live d us opt m live i ps := by
  constructor
  · intro start found owners p mem code file sec _ same
    have marked : ∀ p ∈ alive d.request.gc opt i ps start, p.block.unwind = false → ∀ n, Real us n → p.block.id = m.section n.1 n.2 →
        Marked (roots start) (edges start) n := by
      intro p mem code n real same
      have path : Reach (Broken.rooted d.request.gc opt i ps start).roots
          (LinkPlan.edges (Broken.rooted d.request.gc opt i ps start) (winners i).find) p.block.id := by
        simpa [reachable,Broken.rooted,on,live_exact] using (List.mem_filter.mp mem).2
      have all : ∀ q ∈ alive d.request.gc opt i ps start, q.block.unwind = false → q.block.id = p.block.id → ∀ n, Real us n →
          q.block.id = m.section n.1 n.2 → Marked (roots start) (edges start) n := by
        have whole : ∀ q ∈ alive d.request.gc opt i ps start, ¬Lost i ps q.block.id := fun q mem lost => kept_whole ids owners lost q mem rfl
        have resolve : (winners i).find = oracle i := lookup_oracle i
        have find {id : Nat} {b : Block} (mb : b ∈ selected (Broken.rooted true opt i ps start)) (is : b.id = id)
            (way : Named.Reason opt (Broken.rooted true opt i ps start) start es id) : ∃ q ∈ alive d.request.gc opt i ps start, q.block = b := by
          obtain ⟨mem,chosen⟩ := List.mem_filter.mp mb
          obtain ⟨q,here,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from mem)
          refine ⟨q,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨here,by rw [on]; exact chosen⟩,?_⟩,rfl⟩
          simp only [Function.comp_apply,reachable,Bool.or_eq_true,List.contains_iff_mem,live_exact,on,resolve]
          exact .inr ((reasons start found _).mpr (is ▸ way))
        have path : Named.Reason opt (Broken.rooted true opt i ps start) start es p.block.id := (reasons start found _).mp (by
          rw [resolve,on] at path; exact path)
        clear same real mem code
        have first : ∀ q ∈ alive d.request.gc opt i ps start, q.block.unwind = false → First opt i start es q → ∀ n, Real us n →
            q.block.id = m.section n.1 n.2 → Marked (roots start) (edges start) n := by
          intro q kept code why n real e
          obtain ⟨mem,chosen⟩ := List.mem_filter.mp (List.mem_filter.mp kept).1
          exact ⟨n,(tables start found).rooted q mem code (whole q kept) chosen why n real e,.refl⟩
        generalize p.block.id = id at path ⊢
        induction path with
        | entry => exact fun q kept code is => first q kept code (.entry is)
        | forced mem win => exact fun q kept code is => first q kept code (.forced mem win is)
        | named me force inside => exact fun q kept code is => first q kept code (.named me force (is ▸ inside))
        | @retained b mb keep =>
          intro q kept code is
          obtain ⟨mem,_⟩ := List.mem_filter.mp mb
          obtain ⟨p,here,rfl⟩ := List.mem_map.mp (show b ∈ ps.map Part.block from mem)
          obtain rfl := twin_part ids (List.mem_filter.mp (List.mem_filter.mp kept).1).1 here is
          exact first q kept code (.retained keep)
        | edge before edge ih =>
          intro q mem code is n real e
          have before := (reasons start found _).mpr before
          have edge : _ ∈ LinkPlan.edges _ (oracle i) := edge
          rw [← resolve,← on] at before edge
          obtain ⟨o,mo,plain,at_⟩ := source_kept ids owned lone owners before edge mem code is
          have safe := whole q mem
          obtain ⟨mem,chosen⟩ := List.mem_filter.mp (List.mem_filter.mp mem).1
          obtain ⟨mem',chosen'⟩ := List.mem_filter.mp (List.mem_filter.mp mo).1
          obtain ⟨a,there,e',follows⟩ := (tables start found).followed o mem' q mem plain code safe chosen' chosen (by rw [at_,is]; exact edge) n real e
          obtain ⟨r,root,path⟩ := ih o mo plain at_ a there e'
          exact ⟨r,root,path.trans follows⟩
        | bound before mb me use inside ih =>
          intro q mem code is n real e
          obtain ⟨o,mo,rfl⟩ := find mb rfl before
          have safe := whole q mem
          obtain ⟨mem,chosen⟩ := List.mem_filter.mp (List.mem_filter.mp mem).1
          obtain ⟨mem',chosen'⟩ := List.mem_filter.mp (List.mem_filter.mp mo).1
          have plain : o.block.unwind = false := by
            cases h : o.block.unwind with
            | false => rfl
            | true => rw [lone.bounds o mem' h _ me] at use; cases use
          rcases (tables start found).bounds o mem' q mem plain code safe chosen' chosen _ me use (is ▸ inside) n real e with root | ⟨a,there,e',follows⟩
          · exact ⟨n,root,.refl⟩
          obtain ⟨r,root,path⟩ := ih o mo plain rfl a there e'
          exact ⟨r,root,path.trans follows⟩
      exact all p mem code rfl n real same
    by_cases real : Real us (file,sec)
    case neg => exact (swept start found).beyond _ real
    refine ((swept start found).kept _ (parts p (List.mem_filter.mp (List.mem_filter.mp mem).1).1 code _ real same)).mpr fun dead => ?_
    generalize is : (file,sec) = n at dead real
    replace same : p.block.id = m.section n.1 n.2 := by rw [← is]; exact same
    clear is
    induction dead generalizing p with
    | lost gone => exact kept_whole ids owners (groups _ real ⟨p,(List.mem_filter.mp (List.mem_filter.mp mem).1).1,same⟩ gone) p mem same
    | unmarked _ no => exact no (marked p mem code _ real same)
    | @follower n o at_ _ ih =>
      have there := (List.mem_filter.mp (List.mem_filter.mp mem).1).1
      obtain ⟨real',link⟩ := described p there n o at_ real same
      obtain ⟨q,mq,eq⟩ := owners p mem _ link
      refine ih q mq ?_ real' eq
      cases h : q.block.unwind with
      | false => rfl
      | true => exact absurd (eq ▸ link) (lone.owners q (List.mem_filter.mp (List.mem_filter.mp mq).1).1 h p there)
  · intro _ start found ms members p mem code file sec u here inside same alive_
    have real : Real us (file,sec) := ⟨u,here,inside⟩
    have whole := ((swept start found).kept _ (parts p mem code _ real same)).mp alive_
    refine extra start found ms members p mem code _ real same ?_
    by_contra no
    exact whole (.unmarked (loaded p mem code _ real same) no)

/-- Without --gc-sections only the sections of lost groups go. -/
theorem live_of_groups {d : Demand} {us : List (Parsed σ)} {m : Match}
    {these dropped : Place → Prop} {live : Nat → Nat → Bool} (gc : d.request.gc = false) (swept : Swept these dropped us live)
    (parts : ∀ p ∈ ps, p.block.unwind = false → ∀ n, Real us n → p.block.id = m.section n.1 n.2 → these n)
    (ids : (ps.map (·.block.id)).Nodup) (groups : ∀ n, Real us n → (∃ p ∈ ps, p.block.id = m.section n.1 n.2) → dropped n → Lost i ps (m.section n.1 n.2)) : Live d us opt m live i ps := by
  constructor
  · intro start _ owners p mem code file sec _ same
    have there := (List.mem_filter.mp (List.mem_filter.mp mem).1).1
    by_cases real : Real us (file,sec)
    · exact (swept.kept _ (parts p there code _ real same)).mpr fun lost => kept_whole ids owners (groups _ real ⟨p,there,same⟩ lost) p mem same
    · exact swept.beyond _ real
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
#print axioms owned_of_select
#print axioms live_of_tables
#print axioms live_of_groups
end BaldStage
