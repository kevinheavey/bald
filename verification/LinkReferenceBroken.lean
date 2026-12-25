import LinkReferenceReread
import LinkReferenceRuntime

/-! Inputs that no linker may accept: a name with two definitions, or live
code that uses a name nobody defines. The reference also refuses some
programs that others link, for example without an entry point. -/
namespace LinkReference
open LinkObjects LinkPlan LinkResolve Relr.Elf

/-- The section with this ID belongs to a group that lost, or it is an
associated section (SHF_LINK_ORDER) of one that Bald drops, or of one that
is no part of the program, such as an empty note. The reference has no list
of these. It refuses the link if live code needs one. -/
inductive Spared.Lost (i : Input) (ps : List Part) : Nat → Prop
  | group {id} : id ∈ discarded i → Spared.Lost i ps id
  | follower {p id} : p ∈ ps → p.block.linkOrder = some id → Spared.Lost i ps id → Spared.Lost i ps p.block.id
  | orphan {p id} : p ∈ ps → p.block.linkOrder = some id → (∀ q ∈ ps, q.block.id ≠ id) → Spared.Lost i ps p.block.id

namespace Broken

/-- Names that a linker can define itself. C reserves the leading underscore.
GNU ld also defines .startof.X and .sizeof.X for an output section X. -/
def Reserved (n : SymbolName) : Prop :=
  n.bytes.head? = some 95 ∨ n.bytes ∈ ["etext","edata","end"].map LinkReserved.ascii ∨
    (LinkReserved.ascii ".startof.").isPrefixOf n.bytes ∨ (LinkReserved.ascii ".sizeof.").isPrefixOf n.bytes

instance (n) : Decidable (Reserved n) := by unfold Reserved; infer_instance

/-- No section that the program can contain defines the name, as the command alone reads the files. A linker keeps such a definition
and never puts its own in place of it. If the section is lost, Bald can define the name itself. -/
def Free (reg arc : List ByteArray) (opt : LinkOptions) (mode : ReadMode) (n : SymbolName) : Prop :=
  ∀ i ps a, decodeWith reg arc opt mode = .ok (i,ps,a) → ∀ t, oracle i (key n.bytes) = some t →
    Spared.Lost i ps t.sectionId ∨ ∀ p ∈ ps, p.block.id ≠ t.sectionId

/-- The same command, once the linker has defined some of these names. -/
def Adds (free : SymbolName → Prop) (old new : LinkOptions) : Prop :=
  ∃ defs markers hidden, new = {old with definitions := old.definitions ++ defs, markers, hidden} ∧
    ∀ a ∈ defs, Reserved a.name ∧ free a.name

def rooted (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) (start : Defn) : Source :=
  let base : Source := ⟨i,ps.map Part.block,opt.roots i start,gc,opt.excluded i ps⟩
  {base with roots := base.roots ++ (retainedRoots base ++ opt.scriptRoots base ps)}

def Twice (i : Input) (ps : List Part) : Prop :=
  ∃ k d e, [d,e].Sublist (strong (candidates i k)) ∧
    (∃ p ∈ ps, p.block.id = d.sectionId) ∧ ∃ p ∈ ps, p.block.id = e.sectionId

/-- Each kept section with SHF_LINK_ORDER describes a section that is kept, too. -/
def Owned (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) (start : Defn) : Prop :=
  let live := keptBy (rooted gc opt i ps start) (winners i).find Part.block ps
  ∀ p ∈ live, ∀ id, p.block.linkOrder = some id → ∃ q ∈ live, q.block.id = id

/-- A live section uses a name that nothing defines. GNU ld and Bald drop a section with SHF_LINK_ORDER if they dropped the one that
it describes, for example because its COMDAT group lost, and then nobody misses the names that only this section uses. So
this says nothing about links with such a section, which the reference refuses. A local symbol of a
dropped section does not count, because GNU ld and Bald leave it alone in .gcc_except_table. Some object must need the name, or this one
has a strong definition of it in a section that was dropped. The reference also refuses a weak thread-local name that nothing defines,
but linkers use zero for it. -/
def Missing (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) : Prop :=
  ∃ start k p a, (winners i).find (key opt.start.bytes) = some start ∧ Owned gc opt i ps start ∧
    p ∈ keptBy (rooted gc opt i ps start) (winners i).find Part.block ps ∧ p.block.unwind = false ∧
    a ∈ p.block.sites ∧ a.key = some k ∧ a.weakUndef = false ∧ (winners i).find k = none ∧
    external k = true ∧ (weakOnly i k = false ∨ ∃ d ∈ p.block.object.defs, d.key = k ∧ d.weak = false)

/-- The files that a command selects, once the linker has defined some
names of its own. -/
def Reads (mode : ReadMode) (r : Request) (opt : LinkOptions) (i : Input) (ps : List Part) : Prop :=
  ∃ ms a, archiveGroup r.regular.length r.archives mode = .ok ms ∧ Adds (Free r.regular ms r.options mode) r.options opt ∧
    decodeWith r.regular ms opt mode = .ok (i,ps,a)

/-- Reading succeeds, and no choice of the linker's own names helps. The
first clause is about names, the second about live code. -/
def Contradicts (mode : ReadMode) (r : Request) : Prop :=
  (∃ i ps, Reads mode r r.options i ps) ∧
    ((∀ opt i ps, Reads mode r opt i ps → Twice i ps) ∨
      ∀ opt i ps, Reads mode r opt i ps → Missing r.gc opt i ps)

private theorem selected {gc opt mode i ps a j} (ok : selectParts gc opt mode i ps a = .ok j) :
    ¬(Twice i ps ∨ Missing gc opt i ps) := by
  unfold selectParts at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i start found
  obtain ⟨_,good,ok⟩ := bind_read ok
  obtain ⟨_,ready,_⟩ := bind_read ok
  rintro (⟨k,d,e,two,_⟩ | ⟨first,k,p,a,here,_,live,code,site,use,strong,none,_⟩)
  · have one := ((valid_exact i).mp ((Bool.and_eq_true _ _).mp (checked good)).1).1 k
    have := two.length_le
    simp only [List.length_cons,List.length_nil] at this
    omega
  · cases found.symm.trans here
    have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (checked ready)).2 p live
    simp only [code,Bool.and_false,Bool.false_or,Bool.and_eq_true] at each
    have bound := List.all_eq_true.mp each.2 a site
    simp [use,none,strong] at bound

theorem parsed {mode r opt ms j} (adds : Adds (Free r.regular ms r.options mode) r.options opt)
    (members : archiveGroup r.regular.length r.archives mode = .ok ms)
    (ok : parseWith r.regular ms r.gc opt mode = .ok j) : ¬Contradicts mode r := by
  intro bad
  obtain ⟨⟨i,ps,a⟩,decoded,ok⟩ := bind_read ok
  have read : Reads mode r opt i ps := ⟨ms,a,members,adds,decoded⟩
  exact selected ok (bad.2.imp (· opt i ps read) (· opt i ps read))

theorem runtime {r b} (ok : Runtime.link r = .ok b) : ¬Contradicts .runtime r := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  unfold Runtime.prepare at ready
  obtain ⟨⟨j,files⟩,read,_⟩ := bind_read ready
  unfold Runtime.input at read
  obtain ⟨_,_,read⟩ := bind_read read
  obtain ⟨ms,members,read⟩ := bind_read read
  dsimp only at read
  obtain ⟨_,_,read⟩ := bind_read read
  obtain ⟨j,made,_⟩ := bind_read read
  exact parsed ⟨[],r.options.markers,r.options.hidden,by simp,by simp⟩ members made

/-- The files that the command selects do not define the name. -/
private def Gone (r : Request) (n : SymbolName) : Prop :=
  ∀ ms i ps a, r.members = .ok ms → decodeWith r.regular ms r.options .reference = .ok (i,ps,a) → lookup i (key n.bytes) = none

private theorem gone {r : Request} {ms i ps a} {n : SymbolName} (members : r.members = .ok ms)
    (read : decodeWith r.regular ms r.options .reference = .ok (i,ps,a)) (none_ : lookup i (key n.bytes) = none) : Gone r n := by
  intro ms' i' ps' a' members' read'
  cases members.symm.trans members'
  cases read.symm.trans read'
  exact none_

private theorem prepared {r opt j} (adds : Adds (Gone r) r.options opt)
    (ok : prepare {r with options := opt} = .ok j) : ¬Contradicts .reference r := by
  obtain ⟨j,decoded,_⟩ := bind_read ok
  unfold decodedJob at decoded
  obtain ⟨_,_,decoded⟩ := bind_read decoded
  obtain ⟨ms,members,decoded⟩ := bind_read decoded
  obtain ⟨_,_,decoded⟩ := bind_read decoded
  obtain ⟨j,made,_⟩ := bind_read decoded
  obtain ⟨defs,markers,hidden,eq,names⟩ := adds
  refine parsed ⟨defs,markers,hidden,eq,fun a mem => ⟨(names a mem).1,?_⟩⟩ members made
  intro i ps a' read t win
  rw [← lookup_oracle,(names a mem).2 ms i ps a' members read] at win
  cases win

private theorem dunder {xs : List Nat} (h : xs.head? = some 95) (ys : List Nat) :
    (xs ++ ys).head? = some 95 := by
  cases xs <;> simp_all

private theorem marked (k : LinkArrays.Family) (stop : Bool) : (k.marker stop).head? = some 95 := by
  cases k <;> cases stop <;> decide

theorem available_reserved {r i ps s} (mem : s ∈ Boundaries.available r i ps) : Reserved s.name := by
  unfold Boundaries.available at mem
  rcases List.mem_append.mp mem with fixed | mem
  · have all : ∀ s ∈ Boundaries.names, Reserved s.name := by decide
    exact all s (List.mem_filter.mp fixed).1
  rcases List.mem_append.mp mem with iplt | empty
  · unfold Boundaries.ipltSymbols at iplt
    split at iplt
    · cases iplt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at iplt
    rcases iplt with rfl | rfl
    · exact .inl (show (LinkReserved.ascii "__rela_iplt_start").head? = some 95 by decide)
    · exact .inl (show (LinkReserved.ascii "__rela_iplt_end").head? = some 95 by decide)
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp empty
    exact .inl (marked z.family z.stop)

private theorem spelled (name : Name) (stop : Bool) : (SectionBounds.spelling name stop).head? = some 95 := by
  unfold SectionBounds.spelling
  split
  · exact marked ..
  · exact dunder (by cases stop <;> decide) _

private theorem edge_reserved {r j s} (h : SectionBounds.Unresolved r j s) : Reserved s.name := by
  obtain ⟨_,_,_,_,_,_,_,_,spell,_⟩ := h
  exact .inl (spell ▸ spelled ..)

private theorem candidate_name {k s} (made : SectionBounds.Absent.candidate k = some s) :
    s.name.bytes.head? = some 95 := by
  unfold SectionBounds.Absent.candidate at made
  simp only at made
  repeat' split at made
  all_goals first | contradiction | skip
  all_goals
    obtain rfl := Option.some.inj made
    rename_i built _
    unfold SectionBounds.edge at built
    dsimp only at built
    split at built <;> cases built
    exact spelled ..

private theorem absent_reserved {r : Request} {j : LinkObjects.Job} {s} (h : SectionBounds.Missing r j s) :
    Reserved s.name := by
  obtain ⟨_,i,ps,_,_,_,_,found⟩ := h
  unfold SectionBounds.Absent.find at found
  split at found
  · cases found
  obtain ⟨k,_,made⟩ := List.mem_filterMap.mp (List.mem_filter.mp found).1
  rcases SectionBounds.Absent.either made with made | ⟨_,mem⟩
  · exact .inl (candidate_name made)
  · exact .inl (lacking_reserved mem)

private theorem resolvable {r base p loadMap} (adds : Adds (Gone r) r.options base.options)
    (same : base = {r with options := base.options})
    (slots : p.supplied ≠ [] → ∀ ms i ps a, r.members = .ok ms → decodeWith r.regular ms r.options .reference = .ok (i,ps,a) →
      (select p.job.source.input).map Object.fileSlot = (select i).map Object.fileSlot) (ok : Boundaries.resolveWith base loadMap = .ok p) :
    ¬Contradicts .reference r := by
  obtain ⟨ps,made,claims⟩ := Boundaries.resolvedWith ok
  obtain ⟨defs,markers,hidden,eq,names⟩ := adds
  have form : Boundaries.supply base p.supplied ps =
      {r with options := (Boundaries.supply base p.supplied ps).options} := by
    rw [same]; rfl
  rw [form] at made
  refine prepared ⟨defs ++ p.supplied.map (Boundaries.assignment ps),
    (Boundaries.supply base p.supplied ps).options.markers,
    (Boundaries.supply base p.supplied ps).options.hidden,?_,?_⟩ made
  · simp only [Boundaries.supply]
    rw [eq]
    simp only [List.append_assoc]
  · intro a mem
    rcases List.mem_append.mp mem with old | new
    · exact names a old
    · obtain ⟨s,here,rfl⟩ := List.mem_map.mp new
      obtain ⟨ms,i₁,ps₁,a₁,members,read,slots₁,avail,none_,_⟩ := (claims s here).1
      refine ⟨available_reserved avail,?_⟩
      intro ms' i₀ ps₀ a₀ members₀ read₀
      rw [same] at members read
      cases members₀.symm.trans members
      change lookup i₀ (key s.name.bytes) = none
      cases win : oracle i₀ (key s.name.bytes) with
      | none => rw [lookup_oracle,win]
      | some t =>
        -- The names that the linker defined before do not hide it.
        have found := Targets.same_found read₀ read (slots₁.symm.trans (slots (List.ne_nil_of_mem here) _ _ _ _ members₀ read₀))
            (congrArg LinkOptions.definitions eq) fun a mem same => by
          have := (names a mem).2 _ _ _ _ members₀ read₀
          rw [show key a.name.bytes = _ from same,lookup_oracle,win] at this
          cases this
        rw [lookup_oracle,found,win] at none_
        cases none_

theorem ordinary {r b} (ok : Entities.link r = .ok b) : ¬Contradicts .reference r := by
  obtain ⟨j,found,_⟩ := bind_read ok
  rcases (Entities.resolved found).2 with ⟨p,made,_⟩ | ⟨p,made,_⟩
  · refine resolvable ⟨[],r.options.markers,r.options.hidden,by simp,by simp⟩ rfl ?_ made
    intro some_ ms i ps a members read
    obtain ⟨_,_,claims⟩ := Boundaries.resolvedWith made
    obtain ⟨s,here⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨_,_,_,_,members',read',slots,_⟩ := (claims s here).1
    cases members.symm.trans members'
    cases read.symm.trans read'
    exact slots
  · obtain ⟨_,resolved,ignored,_,absent,⟨ms,i,ps,xs,members,read,slots,dynamic,_⟩,bound⟩ := SectionBounds.provided made
    have edge {j e} (h : SectionBounds.Unresolved r j e) : Reserved e.name ∧ Gone r e.name := by
      refine ⟨edge_reserved h,?_⟩
      obtain ⟨_,_,_,_,members,read,_,_,_,_,none_,_⟩ := h
      exact gone members read none_
    refine resolvable ⟨(if p.weakDynamic then [WeakDynamic.zero] else []) ++
      (p.omitted.map SectionBounds.dormant ++ p.supplied.map SectionBounds.Binding.assignment),
      r.options.markers ++ p.supplied.map SectionBounds.Binding.marker,r.options.hidden,?_,?_⟩ rfl ?_ resolved
    · simp only [SectionBounds.supply,WeakDynamic.supply,List.append_assoc]
    · intro a mem
      rcases List.mem_append.mp mem with dyn | mem
      · split at dyn
        · rename_i on
          cases List.mem_singleton.mp dyn
          exact ⟨.inl (by decide),gone members read (WeakDynamic.eligible (dynamic ▸ on)).2.2.1⟩
        · cases dyn
      rcases List.mem_append.mp mem with away | given
      · obtain ⟨e,here,rfl⟩ := List.mem_map.mp away
        rcases List.mem_append.mp here with dead | none_
        · exact edge (ignored e dead)
        · refine ⟨absent_reserved (absent e none_),?_⟩
          obtain ⟨_,_,_,_,members,read,_,found⟩ := absent e none_
          unfold SectionBounds.Absent.find at found
          split at found
          · cases found
          have free := (List.mem_filter.mp found).2
          simp only [SectionBounds.Absent.eligible,Bool.and_eq_true,Option.isNone_iff_eq_none] at free
          exact gone members read free.1.1.1
      · obtain ⟨x,here,rfl⟩ := List.mem_map.mp given
        exact edge (bound x here).1
    · intro _ ms' i' ps' a' members' read'
      cases members.symm.trans members'
      cases read.symm.trans read'
      exact slots

end LinkReference.Broken
