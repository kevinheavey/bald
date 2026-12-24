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

/-- What the proofs about Bald's functions say about the tables of one link. -/
structure Marking (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (words : List (List Nat)) (roots : Set Place)
    (edges : Place → Place → Prop) (collectable : Place → Prop) (live : Nat → Nat → Bool) : Prop where
  follows : Follows raw us b edges
  starts : Starts raw us b words roots edges
  edge : ∀ a n, edges a n → Edge raw us b a n
  origin : ∀ n ∈ roots, Origin raw us b words n
  swept : Swept (fun n => b.dropped n.1 n.2 = true) collectable (Marked roots edges) us live
  loaded : ∀ n old f s called, Shows raw n old f s called → Edited.unwinds old f s = false → called ≠ LinkReserved.ascii ".sframe" →
    collectable n

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ}

/-- The reference checks its unwind records, so nothing else leads to or from them. -/
theorem lone_of_read {opt : LinkOptions} {i : Input} {ps : List Part} (h : Decoded d opt i ps) (es : List SectionBounds.Edge) : Lone es ps := by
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
    (firm : ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Firm d raw us m b i ps)
    (bare : ∀ a old f s, Holds raw a old f → s ∈ f.sections.toList → s.flags &&& 2 ≠ 0 → Edited.called old f s ≠ some (LinkReserved.ascii ".sframe"))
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
  refine live_of_tables (es := es) (roots := fun _ => roots) (edges := fun _ => edges) gc ?_ reasons ?_ (fun _ _ => tables.swept)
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
      exact h.bounded (worlds _ _ _ .plain first) starts mq mp plain whole chosen (stems e me) use inside real here
  · intro start found ms' members' p mp code n real here marked
    exact h.extra (firm opt i ps offer decoded) (fun n root => words ▸ tables.origin n root) tables.edge members' _ mp real here marked
  · intro p mp code n real here
    obtain ⟨_,_,_,_,_,_,_,_,_,seat⟩ := h.seat members made mp real here
    have shows := seat.shows.1
    exact tables.loaded _ _ _ _ _ shows (seat.unread code) fun is => bare _ _ _ _ shows.holds shows.here shows.loaded (shows.named.trans (by rw [is]))

#print axioms live_of_bald
end BaldStage
