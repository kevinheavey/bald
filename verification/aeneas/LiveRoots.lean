import LiveGraph
import LinkReferenceNamedLive

/-! Stage 82: the sections where the reference starts are among Bald's roots, and what a title like `__start_x` stands for is
reachable from the code that uses it. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- No file defines the name. It can still be one that Bald defines itself. -/
def Open : bald_resolve_types.Definition → Prop
  | .Section _ | .Common .. | .Absolute .. => False
  | _ => True

/-- A loaded section of an input file, and its name. -/
structure Shows (raw : List ByteArray) (n : Place) (old : ByteArray) (f : FileInfo) (s : Objects.Section) (called : List Nat) : Prop where
  holds : Holds raw n.1 old f
  here : s ∈ f.sections.toList
  index : s.index = n.2
  loaded : s.flags &&& 2 ≠ 0
  /-- It has no SHF_EXCLUDE. -/
  stays : s.flags &&& 0x80000000 = 0
  named : Edited.called old f s = some called

/-- Where section GC starts at least, if the command names these words: the entry point and the arguments of -u. The last field is about
edges to what `__start_x` selects. The theorems about the functions that fill the tables say so. -/
structure Starts (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (words : List (List Nat)) (roots : Set Place)
    (edges : Place → Place → Prop) : Prop where
  named : ∀ file old f sym y n, Holds raw file old f → f.symbols[sym]? = some y → y.binding ≠ 0 →
    (∃ w ∈ words, Edited.Renames w y.name) → Leads us b file sym n → Real us n → n.2 ≠ 0 → b.dropped n.1 n.2 ≠ true → n ∈ roots
  pinned : ∀ n old f s called, Shows raw n old f s called → b.dropped n.1 n.2 ≠ true →
    (s.flags &&& 0x200000 ≠ 0 ∨ s.kind = 7 ∧ s.flags = 2 ∨ (LinkArrays.family called).isSome ∨ startup called s.flags = true) → n ∈ roots
  marked : ∀ file old f q s sym y g x stop n old' f' s', Holds raw file old f → q ∈ f.sections.toList → q.relocations = true →
    s ∈ f.sections.toList → q.info = s.index → s.flags &&& 2 ≠ 0 → Edited.unwinds old f s = false →
    (∀ w, Edited.called old f s = some w → ¬Equivalence.Traced w) → sym ∈ Edited.symbolsOf old q → sym ≠ 0 →
    f.symbols[sym]? = some y → y.binding ≠ 0 → Edited.Renames (SectionBounds.spelling x stop) y.name →
    b.of us file sym = some g → Open g.def → sectionIdentifier x = true → Shows raw n old' f' s' x → b.dropped n.1 n.2 ≠ true →
      edges (file,s.index) n

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt opt₀ : LinkOptions}
  {i i₀ : Input} {ps ps₀ : List Part}

theorem Linking.kept_group (h : Linking x d raw us m b opt i ps) {p : Part} (mem : p ∈ ps) (whole : ¬Lost i ps p.block.id) {n : Place}
    (real : Real us n) (here : p.block.id = m.section n.1 n.2) : b.dropped n.1 n.2 ≠ true := by
  obtain ⟨u,parsed,_⟩ := real
  intro gone
  exact whole (here ▸ (h.bound.groups n.1 n.2 (List.getElem?_eq_some_iff.mp parsed).choose ⟨p,mem,here⟩).2 gone)

theorem PartHome.keeps {n p idx old new f g} {u : Parsed σ} {s t} (seat : PartHome x d raw us m n p idx old new f g u s t) :
    g.sections[m.place n.1 s.index]? = some t ∧ Edited.keeps old new f g s t = true := by
  obtain ⟨t₂,at₂,_,keep⟩ := seat.copy.moved.kept s seat.old seat.kept
  have := (numbered seat.copy.read seat.from_.here).2.1
  rw [seat.place,at₂] at this
  cases this
  exact ⟨at₂,keep⟩

theorem PartHome.shows {n p idx old new f g} {u : Parsed σ} {s t} (seat : PartHome x d raw us m n p idx old new f g u s t) :
    Shows raw n old f s p.name ∧ s.flags = t.flags ∧ s.kind = t.kind := by
  obtain ⟨at_,keep⟩ := seat.keeps
  unfold Edited.keeps at keep
  simp only [Bool.and_eq_true,beq_iff_eq] at keep
  obtain ⟨⟨⟨⟨⟨_,kind⟩,flags⟩,_⟩,_⟩,_⟩ := keep
  refine ⟨⟨seat.copy.holds,seat.old,seat.index,by rw [← flags]; exact seat.from_.loaded,by rw [← flags]; exact seat.from_.stays,?_⟩,
    flags.symm,kind.symm⟩
  rw [← ((seat.copy.moved.follows rfl).sections s seat.old seat.kept t at_).1]
  obtain ⟨md,made,_,called⟩ := seat.from_.named
  unfold Edited.called
  rw [Sources.names_of (reading_plain d) made,Option.bind_some,show 64*t.index = t.index*64 from Nat.mul_comm ..,called]
  rfl

theorem PartHome.unread {n p idx old new f g} {u : Parsed σ} {s t} (seat : PartHome x d raw us m n p idx old new f g u s t)
    (plain : p.block.unwind = false) : Edited.unwinds old f s = false := by
  obtain ⟨_,keep⟩ := seat.keeps
  unfold Edited.keeps at keep
  simp only [Bool.and_eq_true,beq_iff_eq] at keep
  rw [← keep.1.2]
  obtain ⟨md,made,_,called⟩ := seat.from_.named
  unfold Edited.unwinds
  rw [Sources.names_of (reading_plain d) made,Option.any_some,show 64*t.index = t.index*64 from Nat.mul_comm ..,called]
  exact seat.from_.unwind.symm.trans plain

/-- A section that a word of the command names is a root. -/
theorem Linking.word (h : Linking x d raw us m b opt i ps) {words : List (List Nat)} {roots : Set Place} {edges : Place → Place → Prop}
    (starts : Starts raw us b words roots edges) {w : SymbolName} (word : w.bytes ∈ words) {e : Defn} (win : oracle i (key w.bytes) = some e)
    {p : Part} (mem : p ∈ ps) (whole : ¬Lost i ps p.block.id) (same : p.block.id = e.sectionId) {n : Place} (real : Real us n)
    (here : p.block.id = m.section n.1 n.2) : n ∈ roots := by
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mem real here
  have small := numbered seat.copy.read seat.from_.here
  have number := seat.from_.id
  have low : t.index < LinkIndex.stride := by unfold LinkIndex.stride; omega
  have positive : t.index ≠ 0 := by
    have := seat.from_.lasting
    unfold Edited.lasting at this
    simp only [Bool.and_eq_true,bne_iff_ne] at this
    exact this.1.1.1
  obtain ⟨idx',new',g',sym',y,there',read',row,global,spelled,at_⟩ := Targets.global_defn (reading_plain d) made w.small win
    (by rw [← same,number]; omega) (by rw [← same,number,(LinkIndex.split low).2]; unfold LinkIndex.stride at low; unfold LinkIndex.inputCommon; omega)
  rw [← same,number] at at_
  obtain ⟨rfl,_⟩ := (LinkIndex.unique low (sect_small read' row)).mp at_
  obtain rfl := Option.some.inj (there.symm.trans there')
  obtain rfl := Except.ok.inj (seat.copy.read.symm.trans read')
  obtain ⟨sym,z,origin,rfl⟩ := seat.copy.moved.onto_symbols rfl sym' y ⟨row,global⟩
  have lead := h.leads members made seat.copy there seat.from_.sorted (Array.getElem?_eq_some_iff.mp origin.1).choose row
    (by rw [ite_eq_right global,spelled]) win mem whole same real here
  exact starts.named _ _ _ _ _ _ seat.copy.holds origin.1 origin.2
    ⟨_,word,by rw [← spelled]; exact seat.copy.moved.names rfl sym z y origin row⟩ lead real seat.nonzero (h.kept_group mem whole real here)

/-- What the reference keeps for itself is a root, but for names like `__start_x` that the command asks for. -/
theorem Linking.rooted (h : Linking x d raw us m b opt i ps) {words : List (List Nat)} {roots : Set Place} {edges : Place → Place → Prop}
    (starts : Starts raw us b words roots edges) (entry : opt.start.bytes ∈ words) (forced : ∀ w ∈ opt.forced, w.bytes ∈ words)
    {start : Defn} (found : oracle i (key opt.start.bytes) = some start) {es : List SectionBounds.Edge} (asked : ∀ e ∈ es, e.forced opt = false)
    {p : Part} (mem : p ∈ ps) (whole : ¬Lost i ps p.block.id) (first : First opt i start es p) {n : Place} (real : Real us n)
    (here : p.block.id = m.section n.1 n.2) : n ∈ roots := by
  cases first with
  | entry same => exact h.word starts entry found mem whole same real here
  | forced word win same => exact h.word starts (forced _ word) win mem whole same real here
  | named me force _ => rw [asked _ me] at force; cases force
  | retained keep =>
    obtain ⟨ms,xs,members,made⟩ := h.decoded.read
    obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mem real here
    obtain ⟨shows,flags,kind⟩ := seat.shows
    refine starts.pinned _ _ _ _ _ shows (h.kept_group mem whole real here) ?_
    rw [flags,kind]
    exact seat.from_.retain keep

/-- What the reference knows about a name like `__start_x` when it finds out that live code uses it. No file defines it. -/
structure Stem (e : SectionBounds.Edge) (i₀ : Input) (ps₀ : List Part) : Prop where
  spelled : ∃ stop, e.name.bytes = SectionBounds.spelling e.secName stop
  named : SectionBounds.named e.secName = true
  ids : ∀ id ∈ e.ids, ∃ p ∈ ps₀, p.block.id = id ∧ LinkArrays.canonical p.name = e.secName
  undefined : oracle i₀ (key e.name.bytes) = none

theorem stem_of_request {e : SectionBounds.Edge} (h : e ∈ SectionBounds.requests opt₀ i₀ ps₀) : Stem e i₀ ps₀ := by
  unfold SectionBounds.requests at h
  dsimp only at h
  obtain ⟨here,rest⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true] at rest
  obtain ⟨title,mn,here⟩ := List.mem_flatMap.mp here
  obtain ⟨stop,_,made⟩ := List.mem_filterMap.mp here
  have good := (List.mem_filter.mp (List.mem_eraseDups.mp mn)).2
  unfold SectionBounds.edge at made
  dsimp only at made
  split at made
  case isFalse => cases made
  cases made
  refine ⟨⟨stop,rfl⟩,good,fun id mem => ?_,?_⟩
  · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mp,same⟩ := List.mem_filter.mp mp
    exact ⟨p,by unfold SectionBounds.surviving at mp; exact (List.mem_filter.mp mp).1,rfl,beq_iff_eq.mp same⟩
  · have := rest.2
    rw [← lookup_oracle]
    exact Option.isNone_iff_eq_none.mp this

/-- Code that uses `__start_x` leads to the sections that the name stands for. Bald keeps constructor tables anyway.
`h₀` is about the reading before the reference defines such names. -/
theorem Linking.bounded (h : Linking x d raw us m b opt i ps) (h₀ : Linking x d raw us m b opt₀ i₀ ps₀) {words : List (List Nat)}
    {roots : Set Place} {edges : Place → Place → Prop} (starts : Starts raw us b words roots edges) {gc : Bool} {start : Defn}
    {q p : Part} (mq : q ∈ ps) (mp : p ∈ ps) (plain : q.block.unwind = false) (whole : ¬Lost i ps p.block.id)
    (chosen : belongs (Broken.rooted gc opt i ps start) q.block = true) {e : SectionBounds.Edge} (stem : Stem e i₀ ps₀)
    (use : e.use q.block = true) (inside : p.block.id ∈ e.ids)
    (bare : ∀ a old f s, Holds raw a old f → s ∈ f.sections.toList → Edited.lasting s = true → s.flags &&& 2 ≠ 0 → ∀ n, Edited.called old f s = some n → ¬Equivalence.Traced n)
    {n : Place} (real : Real us n) (here : p.block.id = m.section n.1 n.2) :
    n ∈ roots ∨ ∃ a, Real us a ∧ q.block.id = m.section a.1 a.2 ∧ Relation.ReflTransGen edges a n := by
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨ms₀,xs₀,members₀,made₀⟩ := h₀.decoded.read
  cases members.symm.trans members₀
  obtain ⟨idxp,oldp,newp,fp,gp,up,sp,tp,therep,seatp⟩ := h.seat members made mp real here
  have safe := h.kept_group mp whole real here
  obtain ⟨showsp,flags,kind⟩ := seatp.shows
  -- The section had the same name before.
  have title : LinkArrays.canonical p.name = e.secName := by
    obtain ⟨p₀,mp₀,same,title⟩ := stem.ids _ inside
    have low := numbered seatp.copy.read seatp.from_.here
    rcases Sources.part_source (reading_plain d) made₀ p₀ mp₀ with ⟨c,_,rfl⟩ | ⟨idx,new,g,t,member,from_⟩
    · exfalso
      rw [seatp.from_.id] at same
      simp only [commonPart,Common.defn] at same
      have := (LinkIndex.unique (by unfold LinkIndex.stride inputCommon; omega) (by unfold LinkIndex.stride; omega)).mp same
      unfold inputCommon at this
      omega
    · have low' := numbered from_.read from_.here
      rw [seatp.from_.id,from_.id] at same
      obtain ⟨rfl,eq⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp same
      obtain rfl := Option.some.inj ((List.mk_mem_indexed_iff_getElem?.mp member).symm.trans therep)
      obtain rfl := Except.ok.inj (from_.read.symm.trans seatp.copy.read)
      obtain ⟨md,made,_,called⟩ := from_.named
      obtain ⟨md',made',_,called'⟩ := seatp.from_.named
      cases made.symm.trans made'
      rw [eq,called'] at called
      rw [Except.ok.inj called]
      exact title
  cases fam : (LinkArrays.family p.name).isSome with
  | true => exact .inl (starts.pinned _ _ _ _ _ showsp safe (.inr (.inr (.inl fam))))
  | false =>
  have fam : LinkArrays.family p.name = none := by simpa using fam
  have title : p.name = e.secName := by rw [← title]; simp [LinkArrays.canonical,LinkArrays.rename,fam]
  have word : sectionIdentifier p.name = true := by
    have := stem.named
    unfold SectionBounds.named at this
    rw [← title,fam] at this
    simpa using this
  have uses : (∃ a ∈ q.block.sites, a.key = some (key e.name.bytes)) ∨ ∃ k ∈ q.block.markers, k.key = key e.name.bytes := by
    simpa [SectionBounds.Edge.use] using use
  obtain ⟨a,ra,at_⟩ := h.source members made mq chosen (by
    rcases uses with ⟨a,ma,is⟩ | ⟨k,mk,_⟩
    · exact .inl ⟨a,ma,by rw [is]; simp⟩
    · exact .inr (.inl (List.ne_nil_of_mem mk)))
  refine .inr ⟨a,ra,at_,?_⟩
  obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mq ra at_
  obtain ⟨pos,mr,some_,y,at₁,is⟩ : ∃ pos ∈ rowOffsets g t, Sources.Uses idx new g pos (key e.name.bytes) := by
    rcases uses with ⟨a,ma,is⟩ | ⟨k,mk,is⟩
    · exact (seat.from_.sites a ma).2 _ is
    · rw [← is]; exact seat.from_.markers k mk
  by_cases loc : y.binding = 0
  · rw [ite_eq_left loc] at is
    exact absurd is (separate_names e.name.small _ _)
  rw [ite_eq_right loc] at is
  obtain ⟨_,_,_,_,_,_,_,_,short⟩ := (tables seat.copy.read).symbol at₁
  have spelled : e.name.bytes = y.name := key_unique e.name.small short is
  have few := (Array.getElem?_eq_some_iff.mp at₁).choose
  obtain ⟨r,mr',rel,info,num,mn,left,few',eq⟩ := seat.copy.used seat.old seat.kept seat.from_.here seat.from_.lasting seat.from_.loaded seat.place mr some_ few
  rw [eq] at at₁
  obtain ⟨z,row⟩ : ∃ z, f.symbols[num]? = some z := ⟨_,Array.getElem?_eq_getElem few'⟩
  obtain ⟨y',at₂,same,_⟩ := seat.copy.moved.symbol_home seat.copy.holds.2 row
  obtain rfl := Option.some.inj (at₁.symm.trans at₂)
  have global : z.binding ≠ 0 := by unfold Objects.Symbol.binding at loc ⊢; rw [← same]; exact loc
  obtain ⟨g₀,bound,found⟩ := h₀.bound.names a.1 num y
    ⟨_,old,new,f,g,idx,⟨ms,members,rfl⟩,seat.copy.holds.1,seat.copy.slot,there,seat.copy.holds.2,seat.copy.read,few',at₁⟩ loc
  have none_ := stem.undefined
  rw [spelled] at none_
  have open_ : Open g₀.def := by
    rcases found with found | ⟨_,win,_⟩
    · unfold SameDefinition at found
      split at found
      · obtain ⟨_,win,_⟩ := found; rw [none_] at win; cases win
      · obtain ⟨_,win,_⟩ := found; rw [none_] at win; cases win
      · obtain ⟨_,win,_⟩ := found; rw [none_] at win; cases win
      all_goals (rename_i is; rw [is]; trivial)
    · rw [none_] at win; cases win
  obtain ⟨stop,spells⟩ := stem.spelled
  have := starts.marked a.1 old f r s num z g₀ p.name stop n oldp fp sp seat.copy.holds mr' rel seat.old info
    (by rw [(seat.shows).2.1]; exact seat.from_.loaded) (seat.unread plain)
    (bare _ _ _ _ seat.copy.holds seat.old seat.kept (by rw [(seat.shows).2.1]; exact seat.from_.loaded)) mn left row global
    (by have := seat.copy.moved.names rfl num z y ⟨row,global⟩ at₁; rwa [← spelled,spells,← title] at this) bound open_ word showsp safe
  rw [show s.index = a.2 from seat.index] at this
  exact .single this

#print axioms Linking.rooted
#print axioms Linking.bounded
end BaldStage
