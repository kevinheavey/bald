import BaldJoinImage

/-! The stages together imply the claim about the whole link. Each claim
belongs to one stream of the roadmap, so once all are proved, Bald is
equivalent to the reference. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open CoreLink (Files)
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ] {s : Stages σ}

theorem readable (ok : ParseClaim s) {raw : List (ByteArray × bald_input_origin.Origin)} {us} (ran : raw.mapM s.parse = some us)
    (plain : ∀ b ∈ raw.map Prod.fst, Unmarked b ∧ b.size < 2^32) :
    SameReading us (raw.map Prod.fst) ∧ Tabled s.look us (raw.map Prod.fst) ∧ us.map (·.file.origin) = raw.map Prod.snd := by
  induction raw generalizing us with
  | nil =>
    cases ran
    exact ⟨.nil,.nil,rfl⟩
  | cons b bs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨u,head,vs,tail,rfl⟩ := ran
    have rest : ∀ b ∈ bs.map Prod.fst, Unmarked b ∧ b.size < 2^32 := fun b mem => plain b (List.mem_cons_of_mem _ mem)
    exact ⟨.cons (fun f read => ok.sound _ _ f (plain _ (by simp)).1 head read) (ih tail rest).1,
      .cons (fun f read => ok.indexed _ _ f (plain _ (by simp)).2 head read) (ih tail rest).2.1,
      by simp only [List.map_cons,ok.origin _ _ head,(ih tail rest).2.2]⟩

/-- The inputs mean the same to both linkers. -/
theorem understood (ok : Correct s) {files args d p} (clear : s.Clear files args) (asks : Asks files args d) (plain : Readable d)
    (ran : s.inputs files args = some p) :
    ∃ xs raw m, Understood s files args d xs raw m p ∧
      ∃ opt i ps, Supplied d p.binding.Own opt ∧ Decoded d opt i ps ∧ ¬Broken.Twice i ps := by
  have ran_ := ran
  simp only [Stages.inputs,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨⟨x,xs⟩,first,raw,second,us,third,b,fourth,live,fifth,rfl⟩ := ran
  have one := ok.arguments.sound files args d x xs clear.1 asks first
  obtain ⟨m,two,order⟩ := ok.extract.sound files args d x xs raw asks first one second
  have read : Read s files args x (raw.map Prod.fst) us := ⟨xs,raw,first,second,rfl,third⟩
  obtain ⟨single,native⟩ := clear.2 _ _ _ read
  obtain ⟨three,tabled,origins⟩ := readable ok.parse third native
  rw [← origins] at order
  have four := ok.bind.sound files args d x xs _ m us b asks plain read one two order single three tabled fourth
  have five := ok.live.sound files args d x xs _ m us b live asks plain read fourth one two three four fifth
  exact ⟨xs,_,m,⟨asks,plain,ran_,one,two,three,four,
    ok.bind.owns files args d x xs _ m us b asks plain read one two order single three tabled fourth,five⟩,
    ok.bind.refuses files args d x xs _ m us b asks plain read one two order single three tabled fourth⟩

/-- A file of Bald that the parser refuses is an object that the reference selects. -/
theorem damaged {files args d x xs raw m} {b : ByteArray} (plain : Readable d) (named : Arguments files args x xs)
    (same : Extracted d x raw m) (mem : b ∈ raw) (held : LinkReference.Equivalence.Supplies files args b)
    (unfit : LinkReference.Equivalence.Unfit b) : LinkReference.Equivalence.Damaged files args d := by
  obtain ⟨i,ps,read⟩ := plain
  have shared := same i ps read
  obtain ⟨ms,a,group,decoded⟩ := read.read
  obtain ⟨s,_,_,ran,_,options,_⟩ := named
  obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have slot : k < m.slots.length := shared.length ▸ lt
  obtain ⟨new,there,made,_⟩ := shared.same _ ⟨ms,group,rfl⟩ k _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem slot)
  exact ⟨_,s,held,unfit,ran,_,_,new,i,ps,⟨ms,group,rfl⟩,there,options.finish ▸ made,⟨ms,a,group,decoded⟩,
    (shared.selected _).mpr (.inl (List.getElem_mem slot))⟩

theorem inputs_complete (ok : Correct s) {files args d} (clear : s.Clear files args) (asks : Asks files args d) (linked : Linked files args) :
    (∃ p, s.inputs files args = some p) ∨ LinkReference.Equivalence.Damaged files args d := by
  have plain := readable_of asks linked
  obtain ⟨⟨x,xs⟩,first⟩ := Option.isSome_iff_exists.mp (ok.arguments.complete files args d clear.1 asks linked)
  have one := ok.arguments.sound files args d x xs clear.1 asks first
  obtain ⟨raw,second⟩ := Option.isSome_iff_exists.mp (ok.extract.complete files args d x xs asks first one linked)
  obtain ⟨m,two,order⟩ := ok.extract.sound files args d x xs raw asks first one second
  by_cases each : ∀ b ∈ raw, (s.parse b).isSome
  case neg =>
    simp only [not_forall] at each
    obtain ⟨b,mem,bad⟩ := each
    exact .inr (damaged plain one two (List.mem_map_of_mem mem) (ok.extract.supplied files args d x xs raw asks first one second b mem)
      ((ok.parse.complete b).resolve_left bad))
  obtain ⟨us,third⟩ : ∃ us, raw.mapM s.parse = some us := by
    clear second two order
    induction raw with
    | nil => exact ⟨[],rfl⟩
    | cons b bs ih =>
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (each b (by simp))
      obtain ⟨us,hs⟩ := ih fun b mem => each b (List.mem_cons_of_mem _ mem)
      exact ⟨u :: us,by simp [List.mapM_cons,hu,hs]⟩
  have read : Read s files args x (raw.map Prod.fst) us := ⟨xs,raw,first,second,rfl,third⟩
  obtain ⟨single,native⟩ := clear.2 _ _ _ read
  obtain ⟨three,tabled,origins⟩ := readable ok.parse third native
  rw [← origins] at order
  obtain ⟨b,fourth⟩ := Option.isSome_iff_exists.mp (ok.bind.complete files args d x xs _ m us asks plain read one two order single three tabled linked)
  have four := ok.bind.sound files args d x xs _ m us b asks plain read one two order single three tabled fourth
  obtain ⟨live,fifth⟩ := Option.isSome_iff_exists.mp
    (ok.live.complete files args d x xs _ m us b asks plain read fourth one two three four linked)
  exact .inl ⟨⟨x,us,b,live⟩,by simp [Stages.inputs,first,second,third,fourth,fifth]⟩

/-- Every target has a plan in Bald's sections, if no field uses an address outside of a merged section. -/
theorem planned (ok : Correct s) {files args d xs raw m p n sizes o t}
    (u : Understood s files args d xs raw m p) (linked : Linked files args) (scan : s.scan p = some n)
    (unwind : s.unwind p = some sizes) (arrange : s.arrange p n sizes = some o) (chosen : Selects d t)
    (tidy : ¬Strays o m t) :
    ∃ g, Planned d raw m p sizes o t g := by
  have knows := u.knows chosen
  have scanned := chosen.scanned u.asks
  obtain ⟨stored,joined,place,mixes,whole⟩ :=
    ok.arrange.whole files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned
  obtain ⟨g,store,same,merged⟩ :=
    ok.arrange.entries files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned tidy stored joined place mixes
  exact ⟨g,knows,scanned,whole g store same merged,merged⟩

theorem assigned (ok : Correct s) {files args d xs raw m p n sizes o a}
    (u : Understood s files args d xs raw m p) (linked : Linked files args) (scan : s.scan p = some n)
    (unwind : s.unwind p = some sizes) (arrange : s.arrange p n sizes = some o) (assign : s.assign p o = some a) :
    (∃ t g, Placed s files args d xs raw m p sizes o a t g) ∨
      (LinkReference.Equivalence.Unmergeable d ∧ ∀ old, s.apply p o a old = none) := by
  obtain ⟨t,chosen,sound⟩ := ok.assign.sound files args d xs raw m p n sizes o a u linked scan unwind arrange assign
  by_cases strays : Strays o m t
  · exact .inr (ok.arrange.strays files args d xs raw m p n sizes o a u linked scan unwind arrange assign t (u.knows chosen)
      (chosen.scanned u.asks) strays)
  obtain ⟨g,plan⟩ := planned ok u linked scan unwind arrange chosen strays
  exact .inl ⟨t,g,u,linked,⟨n,scan,unwind,arrange,assign⟩,plan,sound g plan⟩

theorem Planned.plain {files args d xs raw m p sizes o t g} (u : Understood s files args d xs raw m p)
    (h : Planned d raw m p sizes o t g) : t.job.options.script = none :=
  (h.knows.selects.world (own := p.binding.Own) (script u.asks) u.owns).1

/-- The bytes before the build ID are a finished image. -/
theorem written (ok : Correct s) {files args d xs raw m p sizes o a t g out}
    (h : Placed s files args d xs raw m p sizes o a t g) (ran : s.write p o a = some out) :
    ∃ own, LinkFinish.Extends own out ∧ Finished d m o a t g own := by
  obtain ⟨n,extent,room_,_⟩ := ok.headers.extent files args d xs raw m p sizes o a t g h
  simp only [Stages.write,Option.bind_eq_bind,Option.bind_eq_some_iff,extent,Option.some.injEq,exists_eq_left'] at ran
  obtain ⟨b1,first,b2,second,b3,third,last⟩ := ran
  have one := ok.apply.sound files args d xs raw m p sizes o a t g _ b1 h (by rwa [zeros_size]) first
  have size1 : b1.size = n := one.touches.1.trans (zeros_size n)
  have two := ok.unwind.sound files args d xs raw m p sizes o a t g b1 b2 h (size1 ▸ room_) (fresh_frames h.addressed room_ one) second
  have blank := still_blank h.planned.arranged h.addressed one two (zeros_blank h.addressed room_)
  have three := ok.headers.sound files args d xs raw m p sizes o a t g n b2 b3 h extent (two.touches.1.trans size1) blank third
  exact ⟨b3,ok.headers.identified files args d xs raw m p sizes o a t g n b2 b3 out h extent
      (two.touches.1.trans size1) blank third three last,
    finished h.planned.arranged h.addressed one two three⟩

theorem cut_source {d : Demand} {b l j} (g : Plan) (ids : g.entries = [] ∨ Entities.Divides (Named.store j g.stored) g.entries)
    (h : LinkReference.Equivalence.Source d.request b l j) :
    LinkReference.Equivalence.Source d.request b l (Frames.Audit.cut (Named.store j g.stored) g.entries) := by
  unfold Frames.Audit.cut
  split
  · exact .stored _ h
  · rename_i some_
    exact .divided (.stored _ h) (ids.resolve_left fun none => some_ (by simp [none]))

theorem meets (ok : Correct s) {files args d xs raw m p sizes o a t g out}
    (h : Placed s files args d xs raw m p sizes o a t g) (ran : s.write p o a = some out) :
    LinkReference.Equivalence.Meets d out := by
  obtain ⟨own,extends_,done⟩ := written ok h ran
  have plain := h.planned.plain h.understood
  have arranged := h.planned.arranged
  have merged := h.planned.merged
  have image := holds plain arranged merged h.addressed done
  have order := kept arranged merged h.addressed done
  have placed := h.addressed.placed
  obtain ⟨_,headed⟩ := done.headed
  refine ⟨own,extends_,?_⟩
  cases h.planned.knows.selects with
  | @ordinary c j mode found =>
    rw [mode]
    refine .inr ⟨_,_,?_,image,order⟩
    refine cut_source g merged.divides (.unframed (.named found (placed.1.loads ?_)) placed.2)
    rw [headed.table.loaded]
    exact List.filter_eq_self.mpr fun x mem => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
  | @runtime x mode found =>
    rw [mode]
    have scanned := h.planned.scanned
    refine .inr ⟨x,found,⟨{
      layout := g.layout a _
      block := a.block
      backed := g.stored
      entries := g.entries
      extents := ok.unwind.covers d x found mode files args h.understood.asks h.linked
      divided := merged.divides
      implements := .inr image
      contained := scanned.contained x rfl a.block
      follows := merged.follows x rfl
      fields := done.fields.2 x rfl
      template := h.addressed.template x rfl own headed.table headed.size.1 headed.size.2
      ordered := order
      indexed := done.index x rfl }⟩⟩

/-- A field out of reach in Bald's layout shows that the command is crowded. So does a program too large for its unwind index. -/
theorem crowded {files args d xs raw m p sizes o a t g}
    (h : Placed s files args d xs raw m p sizes o a t g) (far : OutOfReach a t g ∨ LinkReference.Equivalence.Wide d (g.whole t a.block)) :
    LinkReference.Equivalence.Crowded d := by
  have arranged := h.planned.arranged
  have merged := h.planned.merged
  have ids : ((g.cut t).parts.map (·.block.id)).Nodup := by
    have all := merged.distinct
    unfold Plan.parts at all
    rw [List.map_append,List.append_assoc] at all
    exact (List.nodup_append.mp all).1
  have pair : (g.cut t).parts.Pairwise fun p q => p.block.id ≠ q.block.id := List.pairwise_map.mp ids
  have separate : (g.cut t).parts.Pairwise fun p q =>
      Apart (g.layout a t) p q ∨ Sharing.shared (g.layout a t) p q = true := by
    refine pair.imp_of_mem ?_
    intro p q left right ne
    unfold Apart Sharing.shared withBase
    rw [at_part merged (List.mem_append_left _ left),at_part merged (List.mem_append_left _ right)]
    by_cases both : g.divided p.block.id ∧ g.divided q.block.id
    · rcases merged.apart _ (.inl rfl) p left q right ne both.1 both.2 with free | ⟨same,over⟩
      · exact .inl (apart arranged merged h.addressed left right free)
      · exact .inr (shared arranged merged h.addressed left right (.refl p) (.refl q) same over)
    · exact .inl (apart arranged merged h.addressed left right (clear arranged merged left right ne both))
  refine ⟨g.layout a t,a.loads,a.block,g.whole t a.block,?_,h.addressed.compact,?_,?_,far⟩
  · have placed := h.addressed.placed
    have divides := merged.divides
    have none_ := h.addressed.ordinary
    clear far separate pair ids
    cases h.planned.knows.selects with
    | ordinary mode found =>
      have empty : a.block = none := by simp [Addresses.block,none_ rfl]
      rw [empty]
      exact .ordinary mode found placed.1 (.inr rfl) divides
    | runtime mode found => exact .runtime mode found divides
  · unfold covered
    rw [covers_ids ((layout_ids g a t).trans (blank_ids g t).symm)]
    exact merged.covered a.block _ (by simp)
  · have kept_ : ((g.whole t a.block).parts.filter fun p => !isTls p.flags).Sublist (g.cut t).parts := by
      have threads := arranged.threads
      unfold Plan.whole
      split
      · exact List.filter_sublist
      · simp only [Tls.Audit.withParts,List.filter_append]
        rw [show (g.tls t).filter (fun p => !isTls p.flags) = [] from
          List.filter_eq_nil_iff.mpr fun p mem => by simp [threads p mem],List.append_nil]
        exact List.filter_sublist
    exact separate.sublist kept_

/-- If every stage meets its claim, each link without a collision of names is
equivalent to the reference. -/
theorem join (ok : Correct s) : LinkReference.Equivalence.EquivalentIf s.Clear s.link where
  accepts files args d clear asks linked := by
    rcases inputs_complete ok clear asks linked with ⟨p,ran⟩ | bad
    case inr => exact .inr (.inr (.inr (.inr bad)))
    obtain ⟨xs,raw,m,u,_⟩ := understood ok clear asks (readable_of asks linked) ran
    rcases ok.scan.complete files args d xs raw m p u linked with some_ | bad
    case inr => exact .inr (.inr (.inr (.inl bad)))
    obtain ⟨n,scan⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨sizes,unwind⟩ := Option.isSome_iff_exists.mp (ok.unwind.sizes files args d xs raw m p u linked)
    rcases ok.arrange.complete files args d xs raw m p n sizes u linked scan unwind with some_ | bad
    case inr => exact .inr (.inr (.inl bad))
    obtain ⟨o,arrange⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨a,assign⟩ := Option.isSome_iff_exists.mp
      (ok.assign.complete files args d xs raw m p n sizes o u linked scan unwind arrange)
    rcases assigned ok u linked scan unwind arrange assign with ⟨t,g,placed⟩ | bad
    case inr => exact .inr (.inr (.inl bad.1))
    obtain ⟨k,extent,room_,most⟩ := ok.headers.extent files args d xs raw m p sizes o a t g placed
    have room0 : a.finish ≤ (zeros k).size := by rwa [zeros_size]
    rcases ok.apply.complete files args d xs raw m p sizes o a t g (zeros k) placed room0 (by rwa [zeros_size]) with some_ | far
    case inr => exact .inr (.inl (crowded placed (.inl far)))
    obtain ⟨b1,first⟩ := Option.isSome_iff_exists.mp some_
    have one := ok.apply.sound files args d xs raw m p sizes o a t g _ b1 placed room0 first
    have size1 : b1.size = k := one.touches.1.trans (zeros_size k)
    rcases ok.unwind.complete files args d xs raw m p sizes o a t g b1 placed (size1 ▸ room_) (size1 ▸ most) with some_ | wide
    case inr => exact .inr (.inl (crowded placed (.inr wide)))
    obtain ⟨b2,second⟩ := Option.isSome_iff_exists.mp some_
    have two := ok.unwind.sound files args d xs raw m p sizes o a t g b1 b2 placed (size1 ▸ room_) (fresh_frames placed.addressed room_ one) second
    have size2 : b2.size = k := two.touches.1.trans size1
    have blank := still_blank placed.planned.arranged placed.addressed one two (zeros_blank placed.addressed room_)
    obtain ⟨b3,out,third,last⟩ := ok.headers.complete files args d xs raw m p sizes o a t g k b2 placed extent size2 blank
    exact .inl (by simp [Stages.link,Stages.write,ran,scan,unwind,arrange,assign,extent,first,second,third,last])
  refuses files args d clear asks bad := by
    cases out : s.link files args with
    | none => rfl
    | some b =>
      have linked : (s.link files args).isSome := by rw [out]; rfl
      simp only [Stages.link,Option.bind_eq_bind,Option.bind_eq_some_iff] at out
      obtain ⟨p,ran,_⟩ := out
      obtain ⟨⟨i,ps,read⟩,bad⟩ := bad
      obtain ⟨xs,raw,m,u,opt,j,qs,supplied,decoded,single⟩ := understood ok clear asks ⟨i,ps,.plain read⟩ ran
      have reads := decoded.reads supplied fun i₀ ps₀ read₀ => (u.bound _ i₀ ps₀ .plain read₀).2.own
      rcases bad with twice | missing
      · exact (single (twice opt j qs reads)).elim
      · exact (ok.scan.refuses files args d xs raw m p u linked opt j qs supplied decoded
          (missing opt j qs reads)).elim
  agrees files args d a b clear asks left right := by
    refine ⟨LinkReference.Equivalence.reference_meets asks left,?_⟩
    have linked : Linked files args := by simp [Linked,left]
    simp only [Stages.link,Option.bind_eq_bind,Option.bind_eq_some_iff] at right
    obtain ⟨p,ran,n,scan,sizes,unwind,o,arrange,a,assign,wrote⟩ := right
    obtain ⟨xs,raw,m,u,_⟩ := understood ok clear asks (readable_of asks linked) ran
    rcases assigned ok u linked scan unwind arrange assign with ⟨t,g,placed⟩ | ⟨_,none_⟩
    · exact meets ok placed wrote
    · simp only [Stages.write,Option.bind_eq_bind,Option.bind_eq_some_iff] at wrote
      obtain ⟨_,_,_,first,_⟩ := wrote
      rw [none_] at first
      cases first

#print axioms join
end BaldStage
