import LiveExtra

/-! Stage 82 for a whole link: what Bald's tables hold gives the claim, whatever names the reference defines itself. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The names like `__start_x` that a choice of options defines. -/
inductive Bounds (d : Demand) : LinkOptions → List SectionBounds.Edge → Prop
  | none {opt} : opt.markers = [] → opt.script = Option.none → Bounds d opt []
  | chosen {c j} : d.mode = .ordinary → Named.Resolves d.request c j →
      Bounds d (c.request d.request).options (c.bounds.map SectionBounds.Binding.edge)

/-- Section `n` has SHF_LINK_ORDER and describes section `o`. -/
def Describes (raw : List ByteArray) (n o : Place) : Prop :=
  ∃ old f s, Holds raw n.1 old f ∧ s ∈ f.sections.toList ∧ s.index = n.2 ∧ s.flags &&& 0x80 ≠ 0 ∧ o = (n.1,s.link) ∧ Solid raw o

/-- An ordinary loaded section. -/
def Loaded (raw : List ByteArray) (n : Place) : Prop := ∃ old f s called, Shows raw n old f s called ∧ Edited.unwinds old f s = false

/-- What the proofs about Bald's functions say about the tables of one link. -/
structure Marking (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (words : List (List Nat)) (roots : Set Place)
    (edges : Place → Place → Prop) (collectable : Place → Prop) (live : Nat → Nat → Bool) : Prop where
  follows : Follows raw us b edges
  starts : Starts raw us b words roots edges
  edge : ∀ a n, edges a n → Edge raw us b a n
  origin : ∀ n ∈ roots, Origin raw us b words n
  swept : Swept (Loaded raw) (Dead (fun n => b.dropped n.1 n.2 = true) collectable (Marked roots edges) (Describes raw)) us live
  loaded : ∀ n old f s called, Shows raw n old f s called → Edited.unwinds old f s = false → ¬Equivalence.Traced called →
    collectable n

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ}

/-- The reference checks its unwind records, so nothing else leads to or from them. -/
theorem lone_of_read {opt : LinkOptions} {i : Input} {ps : List Part} (h : Decoded d opt i ps) (es : List SectionBounds.Edge) : Sole es ps := by
  obtain ⟨ms,xs,_,made⟩ := h.read
  have source {p : Part} (mp : p ∈ ps) (frame : p.block.unwind = true) :
      ∃ idx b f s, (d.request.regular ++ ms)[idx]? = some b ∧ Sources.FromSection d.reading idx b f s p := by
    rcases Sources.part_source (reading_plain d) made p mp with ⟨c,_,rfl⟩ | ⟨idx,b,f,s,member,from_⟩
    · cases frame
    · exact ⟨idx,b,f,s,List.mk_mem_indexed_iff_getElem?.mp member,from_⟩
  constructor
  · intro p mp frame e _
    obtain ⟨idx,b,f,s,_,from_⟩ := source mp frame
    obtain ⟨none_,_,rows,_⟩ := from_.frames frame
    rw [Bool.eq_false_iff]
    intro use
    simp only [SectionBounds.Edge.use,none_,List.any_nil,Bool.or_false,List.any_eq_true,beq_iff_eq] at use
    obtain ⟨a,ma,is⟩ := use
    obtain ⟨pos,mr,_,sym,at_,eq⟩ := (from_.sites a ma).2 _ is
    obtain ⟨sym',at',info⟩ := rows pos mr
    cases at_.symm.trans at'
    rw [ite_eq_left (by unfold Objects.Symbol.binding; rw [info])] at eq
    exact separate_names e.name.small _ _ eq
  · intro p mp frame
    obtain ⟨_,_,_,_,_,from_⟩ := source mp frame
    exact (from_.frames frame).1
  · intro p mp frame g mg
    obtain ⟨_,_,_,_,_,from_⟩ := source mp frame
    exact (from_.frames frame).2.2.2.1 g mg
  · intro p mp frame q mq link
    obtain ⟨idx,b,f,s,at_,from_⟩ := source mp frame
    have few := numbered from_.read from_.here
    rcases Sources.part_source (reading_plain d) made q mq with ⟨c,_,rfl⟩ | ⟨idx',b',f',t,member,from'⟩
    · cases link
    rw [from'.order,from_.id] at link
    unfold orderedOwner at link
    split at link
    · cases link
    rename_i follows
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at follows
    have low := numbered from'.read from'.here
    -- The owner has a number of the same file.
    have narrow : t.link < LinkIndex.stride := by
      have := from'.owned follows.1
      unfold LinkIndex.stride; omega
    obtain ⟨rfl,same⟩ := (LinkIndex.unique narrow (by unfold LinkIndex.stride; omega)).mp (Option.some.inj link)
    obtain rfl := Option.some.inj (at_.symm.trans (List.mk_mem_indexed_iff_getElem?.mp member))
    obtain rfl := Except.ok.inj (from_.read.symm.trans from'.read)
    exact (from_.frames frame).2.2.2.2 t from'.here follows.1 same

theorem live_of_bald {roots : Set Place} {edges : Place → Place → Prop} {collectable : Place → Prop} {live : Nat → Nat → Bool}
    (gc : d.request.gc = true) (script : d.request.options.script = none) (markers : d.request.options.markers = [])
    (worlds : ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Linking x d raw us m b opt i ps)
    (bare : ∀ a old f s, Holds raw a old f → s ∈ f.sections.toList → Edited.lasting s = true → s.flags &&& 2 ≠ 0 → ∀ n, Edited.called old f s = some n → ¬Equivalence.Traced n)
    (asked : ∀ opt es, Bounds d opt es → ∀ e ∈ es, e.forced opt = false)
    (tables : Marking raw us b (Spared.words d.request.options) roots edges collectable live) :
    ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Live d us opt m live i ps := by
  intro opt i ps offer decoded
  have h := worlds opt i ps offer decoded
  obtain ⟨ms,xs,members,made⟩ := decoded.read
  have read := Targets.read (reading_plain d) made
  have words : Spared.words opt = Spared.words d.request.options := by
    cases offer with
    | plain => rfl
    | chosen => rfl
    | supplied given => obtain ⟨_,_,rfl,_⟩ := given; rfl
  -- The names of the reference, where they come from, and that they explain its roots.
  obtain ⟨es,bounds,reasons,stems⟩ : ∃ es, Bounds d opt es ∧ (∀ start, (winners i).find (key opt.start.bytes) = some start → ∀ x,
      Reach (Broken.rooted true opt i ps start).roots (LinkPlan.edges (Broken.rooted true opt i ps start) (oracle i)) x ↔
        Named.Reason opt (Broken.rooted true opt i ps start) start es x) ∧
      (es = [] ∨ ∃ i₀ ps₀, Decoded d d.request.options i₀ ps₀ ∧ ∀ e ∈ es, Stem e i₀ ps₀) := by
    have bare (script : opt.script = none) (markers : opt.markers = []) : ∃ es, Bounds d opt es ∧
        (∀ start, (winners i).find (key opt.start.bytes) = some start → ∀ x,
          Reach (Broken.rooted true opt i ps start).roots (LinkPlan.edges (Broken.rooted true opt i ps start) (oracle i)) x ↔
            Named.Reason opt (Broken.rooted true opt i ps start) start es x) ∧
        (es = [] ∨ ∃ i₀ ps₀, Decoded d d.request.options i₀ ps₀ ∧ ∀ e ∈ es, Stem e i₀ ps₀) :=
      ⟨[],.none markers script,fun _ _ _ => ⟨Named.reasons script markers,Named.Reason.reached (by simp)⟩,.inl rfl⟩
    cases offer with
    | plain => exact bare script markers
    | supplied given => obtain ⟨_,_,rfl,_⟩ := given; exact bare script markers
    | @chosen c j mode found =>
      have reading : d.reading = .reference := by unfold Equivalence.Demand.reading; rw [mode]
      rw [reading] at members made
      refine ⟨_,.chosen mode found,fun start win x => ⟨fun h => ?_,Named.Reason.reached found.hints⟩,.inr ?_⟩
      · have entry : oracle i (key d.request.options.start.bytes) = some start := by rw [← lookup_oracle]; exact win
        exact Named.Reason.options (opt := d.request.options) rfl (found.reasons gc script markers members made entry h)
      · obtain @⟨ms₀,i₀,ps₀,a₀,_,_,_,_,_,members₀,old,_,names,_⟩ := found
        cases members.symm.trans members₀
        refine ⟨i₀,ps₀,⟨⟨ms,a₀,by rw [reading]; exact members,by rw [reading]; exact old⟩⟩,fun e me => ?_⟩
        dsimp only at names
        rw [names.1] at me
        unfold SectionBounds.active at me
        simp only [gc,Bool.not_true,Bool.false_eq_true,ite_false] at me
        exact stem_of_request (List.mem_filter.mp me).1
  refine live_of_tables (es := es) (roots := fun _ => roots) (edges := fun _ => edges) gc ?_ reasons ?_ (fun _ _ => tables.swept) (fun p mp code n real here => ?_) ?_
    (fun n real there gone => (h.bound.groups n.1 n.2 (List.getElem?_eq_some_iff.mp real.choose_spec.1).choose there).2 gone) ?_ read.ids
    (fun p mp a ma => ((read.parts p mp).2 a ma).2.owner) (lone_of_read decoded es)
  · intro start found
    have starts : Starts raw us b (Spared.words opt) roots edges := words ▸ tables.starts
    have win : oracle i (key opt.start.bytes) = some start := by rw [← lookup_oracle]; exact found
    refine ⟨fun p mp plain whole _ first n real here => ?_,fun q mq p mp plain code whole chosen _ e me use inside n real here => ?_,
      fun q mq p mp plain code whole chosen _ edge n real here => h.followed tables.follows mq mp plain code whole chosen bare edge real here⟩
    · exact h.rooted starts List.mem_cons_self (fun w mw => List.mem_cons_of_mem _ (List.mem_map_of_mem mw)) win (asked opt es bounds) mp whole
        first real here
    · rcases stems with rfl | ⟨i₀,ps₀,first,stems⟩
      · cases me
      exact h.bounded (worlds _ _ _ .plain first) starts mq mp plain whole chosen (stems e me) use inside bare real here
  · intro start found ms' members' p mp code n real here marked
    exact h.extra (fun n root => words ▸ tables.origin n root) tables.edge members' _ mp real here marked
  · obtain ⟨_,_,_,_,_,_,_,_,_,seat⟩ := h.seat members made mp real here
    exact ⟨_,_,_,_,seat.shows.1,seat.unread code⟩
  · intro p mp n o owner real here
    obtain ⟨old,f,s,holds,ms_,index,order,rfl,solid⟩ := owner
    obtain ⟨idx,old',new,f',g,u,s',t,_,seat⟩ := h.seat members made mp real here
    obtain ⟨rfl,rfl⟩ := holds.same seat.copy.holds
    obtain rfl := Edited.read_single holds.2 ms_ seat.old (index.trans seat.index.symm)
    obtain ⟨at_,_⟩ := seat.keeps
    have link := ((seat.copy.moved.follows rfl).sections s ms_ seat.kept t at_).2 order
    obtain ⟨_,_,w,holds',mw,is,lw⟩ := solid
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    have is : w.index = s.link := is
    have some_ : t.link ≠ 0 := by
      rw [link]
      intro zero
      have := seat.copy.moved.own w mw lw 0 (by rw [is,zero]; exact seat.copy.moved.fixed.1)
      unfold Edited.lasting at lw
      simp [← this] at lw
    refine ⟨⟨u,seat.copy.parsed,?_⟩,?_⟩
    · have := numbered holds.2 mw
      rw [seat.copy.reads.sections.length_eq]
      simpa [is] using this.1
    · rw [seat.from_.order]
      unfold orderedOwner
      rw [ite_eq_right (by simp [seat.shows.2.1 ▸ order,some_]),link]
      unfold Match.section
      rw [List.getD_eq_getElem?_getD,seat.copy.slot]
      rfl
  · intro p mp code n real here
    obtain ⟨_,_,_,_,_,_,_,_,_,seat⟩ := h.seat members made mp real here
    have shows := seat.shows.1
    exact tables.loaded _ _ _ _ _ shows (seat.unread code) (bare _ _ _ _ shows.holds shows.here seat.kept shows.loaded _ shows.named)

/-- What is left to prove about the stage that finds live sections. The tables are one description of what it computes. It is about the links
for which stages 80 and 81 have done their part, without `--wrap`: only then is a file as tidy as the copy that the reference checks. -/
def Marks (s : Stages σ) : Prop :=
  ∀ files args d x xs raw m us b live, Equivalence.Asks files args d → Readable d → Read s files args x raw us → s.bind x us = some b →
    Arguments files args x xs → Extracted d x raw m → SameReading us raw → x.finish.wrap = [] →
    (∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) → s.live x us b = some live →
      if d.request.gc then ∃ roots edges collectable, Marking raw us b (Spared.words d.request.options) roots edges collectable live
      else Swept (Loaded raw) (fun n => b.dropped n.1 n.2 = true) us live

/-- The links that the proof leaves out: those with `--wrap`, and with `-u` for a name like `__start_x`. -/
structure Aside (files : CoreLink.Files) (args : List String) (d : Demand) (x : Settings) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match)
    (b : Binding σ) : Prop where
  unwrapped : x.finish.wrap = []
  asked : ∀ opt es, Bounds d opt es → ∀ e ∈ es, e.forced opt = false

/-- No input has a table for stack traces, since the claim leaves such links out. -/
theorem Linking.untraced {opt : LinkOptions} {i : Input} {ps : List Part} (h : Linking x d raw us m b opt i ps) {ms : List ByteArray} {xs : List Absolute}
    (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (made : decodeWith d.request.regular ms opt d.reading = .ok (i,ps,xs))
    (none_ : ∀ y, Equivalence.Contributes (d.request.regular ++ ms) i y → ¬Equivalence.Traced y.name)
    {a : Nat} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo} {s : Relr.Elf.Objects.Section} (holds : Holds raw a old f) (ms_ : s ∈ f.sections.toList)
    (ls : Edited.lasting s = true) (loaded : s.flags &&& 2 ≠ 0) {n : List Nat} (named : Edited.called old f s = some n) : ¬Equivalence.Traced n := by
  obtain ⟨idx,new,g,u,there,c,chosen⟩ := h.file members made holds
  obtain ⟨t,mt,_,_,_,flags,_,_,called⟩ := c.new ms_ ls
  rw [named] at called
  unfold Edited.called at called
  obtain ⟨table,at_,called⟩ := Option.bind_eq_some_iff.mp called
  have called : Relr.Elf.Objects.nameAt new table (number new (number new 40 8 + 64*t.index) 4) = .ok n := by
    cases r : Relr.Elf.Objects.nameAt new table (number new (number new 40 8 + 64*t.index) 4) with
    | error _ => rw [r] at called; cases called
    | ok _ => rw [r] at called; cases called; rfl
  exact none_ ⟨t,n,number new ((number new 40 8 + 64*t.index)+48) 8⟩
    ⟨idx,new,g,table,chosen,there,c.read,by simpa using mt,by rw [flags]; exact loaded,at_,called,rfl⟩

/-- Stage 82, if the tables are as `Marking` says. -/
theorem live_sound {s : Stages σ} (marks : Marks s) : ∀ files args d x xs raw m us b live, Equivalence.Asks files args d → Readable d →
    Read s files args x raw us → s.bind x us = some b → Arguments files args x xs → Extracted d x raw m → SameReading us raw →
    (∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) → s.live x us b = some live →
    Aside files args d x raw us m b → ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Live d us opt m live i ps := by
  intro files args d x xs raw m us b live asks readable read bind args_ extracted reading bound ran aside
  have made := marks files args d x xs raw m us b live asks readable read bind args_ extracted reading aside.unwrapped bound ran
  have worlds : ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Linking x d raw us m b opt i ps := fun opt i ps offer decoded =>
    ⟨(bound opt i ps offer decoded).1,reading,by rw [aside.unwrapped]; rfl,decoded,(bound opt i ps offer decoded).2⟩
  cases gc : d.request.gc with
  | false =>
    rw [gc] at made
    intro opt i ps offer decoded
    have h := worlds opt i ps offer decoded
    obtain ⟨ms,xs,members,made'⟩ := decoded.read
    exact live_of_groups gc made (fun p mp code n real here => by
      obtain ⟨_,_,_,_,_,_,_,_,_,seat⟩ := h.seat members made' mp real here
      exact ⟨_,_,_,_,seat.shows.1,seat.unread code⟩) (Targets.read (reading_plain d) made').ids
      fun n real there gone => (h.bound.groups n.1 n.2 (List.getElem?_eq_some_iff.mp real.choose_spec.1).choose there).2 gone
  | true =>
    rw [gc] at made
    obtain ⟨roots,edges,collectable,tables⟩ := made
    obtain ⟨i₀,ps₀,first⟩ := readable
    have h := worlds _ _ _ .plain first
    obtain ⟨ms,xs,members,made'⟩ := first.read
    cases asks with
    | intro _ _ _ _ _ _ _ _ _ _ script markers rest =>
      have traces := (rest ms _ _ _ members made').2.1.traces
      exact live_of_bald gc script markers worlds (fun a old f s holds ms_ ls loaded n named =>
        h.untraced members made' traces holds ms_ ls loaded named) aside.asked tables

#print axioms live_of_bald
#print axioms live_sound
end BaldStage
