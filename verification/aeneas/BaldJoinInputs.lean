import BaldStages

/-! The programs that the reference can select are the ones that stages
80 to 82 describe. This part of the join is about the reference alone. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

theorem selected {gc opt mode i ps a j} (ok : selectParts gc opt mode i ps a = .ok j) :
    ∃ start, (winners i).find (key opt.start.bytes) = some start ∧ j.start = start ∧ j.source.input = i ∧
      j.options = opt ∧ j.parts = alive gc opt i ps start := by
  unfold selectParts at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i start found
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  exact ⟨start,found,rfl,rfl,rfl,rfl⟩

theorem parsed {d : Demand} {opt ms j} (members : archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms)
    (ok : parseWith d.request.regular ms d.request.gc opt d.reading = .ok j) :
    ∃ i ps start, Decoded d opt i ps ∧ (winners i).find (key opt.start.bytes) = some start ∧ j.start = start ∧
      j.source.input = i ∧ j.options = opt ∧ j.parts = alive d.request.gc opt i ps start := by
  obtain ⟨⟨i,ps,a⟩,decoded,ok⟩ := bind_read ok
  obtain ⟨start,found,rest⟩ := selected ok
  exact ⟨i,ps,start,⟨ms,a,members,decoded⟩,found,rest⟩

/-- Each selected program comes from one reading of the files. -/
theorem Selects.world {d : Demand} {t : Target} {own} (plain : d.request.options.script = none) (h : Selects d t)
    (owns : ∀ c j, d.mode = .ordinary → Named.Resolves d.request c j → Backed own c) :
    t.job.options.script = none ∧
    ∃ opt i ps start, Offers d own opt ∧ Decoded d opt i ps ∧ t.job.source.input = i ∧
      (winners i).find (key opt.start.bytes) = some start ∧ t.job.start = start ∧
      ∀ p, p ∈ t.job.parts ++ t.tls ↔ p ∈ alive d.request.gc opt i ps start ∧ p.block.unwind = false := by
  cases h with
  | @ordinary c j mode found =>
    have reading : d.reading = .reference := by simp [Equivalence.Demand.reading,mode]
    have found' := found
    obtain ⟨_,_,_,_,_,_,_,_,_,made,_⟩ := found'
    unfold decodedJob at made
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨ms,members,made⟩ := bind_read made
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨k,read,made⟩ := bind_read made
    obtain ⟨_,_,made⟩ := bind_read made
    cases made
    obtain ⟨i,ps,start,decoded,win,begin_,input,opts,parts⟩ :=
      parsed (d := d) (opt := (c.request d.request).options) (reading ▸ members) (reading ▸ read)
    refine ⟨?_,_,i,ps,start,.chosen mode found (owns c _ mode found),decoded,input,win,begin_,?_⟩
    · change j.options.script = none
      rw [opts]
      exact plain
    · intro p
      simp [Named.unframed,Target.tls,parts]
  | @runtime x mode found =>
    have reading : d.reading = .runtime := by simp [Equivalence.Demand.reading,mode]
    unfold Frames.Audit.prepare at found
    obtain ⟨⟨j,files⟩,input,found⟩ := bind_read found
    simp only [plain,Option.isSome_none,Bool.false_eq_true,ite_false] at found
    obtain ⟨_,_,found⟩ := bind_read found
    obtain ⟨_,_,found⟩ := bind_read found
    cases found
    unfold Runtime.input at input
    obtain ⟨_,_,input⟩ := bind_read input
    obtain ⟨ms,members,input⟩ := bind_read input
    dsimp only at input
    obtain ⟨_,_,input⟩ := bind_read input
    obtain ⟨k,read,input⟩ := bind_read input
    obtain ⟨_,_,input⟩ := bind_read input
    obtain ⟨_,_,input⟩ := bind_read input
    obtain ⟨_,_,input⟩ := bind_read input
    cases input
    obtain ⟨i,ps,start,decoded,win,begin_,input,opts,parts⟩ :=
      parsed (d := d) (opt := d.request.options) (reading ▸ members) (reading ▸ read)
    refine ⟨rfl,_,i,ps,start,.plain,decoded,input,win,begin_,?_⟩
    intro p
    rw [← parts]
    simp only [Target.tls,List.partition_eq_filter_filter,Option.map_some,Option.getD_some,
      List.mem_append,List.mem_filter,Function.comp_apply]
    grind

theorem script {files args d} (asks : Asks files args d) : d.request.options.script = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,plain,_⟩ := asks
  exact plain

/-- Every program that the reference selects has a target for each field. -/
theorem Selects.scanned {files args d t} (asks : Asks files args d) (h : Selects d t) : Scanned t := by
  have plain := script asks
  have unread : Targets.Unread d.request d.reading := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,facts⟩ := asks
    exact fun ms i ps xs members ok => (facts ms i ps xs members ok).2.2.1
  cases h with
  | ordinary on found =>
    obtain ⟨sound,covered⟩ := Targets.ordinary found ((show d.reading = .reference by simp [LinkReference.Equivalence.Demand.reading,on]) ▸ unread)
    refine ⟨sound,?_,fun _ none => nomatch none⟩
    change covers _ (blank _ (_ ++ [])) _ = true
    rw [List.append_nil]
    exact covered
  | runtime on found =>
    obtain ⟨sound,covered,inside⟩ := Targets.runtime found plain ((show d.reading = .runtime by simp [LinkReference.Equivalence.Demand.reading,on]) ▸ unread)
    exact ⟨sound,covered,fun _ same block => by cases same; exact inside block⟩

theorem Understood.knows {s : Stages σ} {files args d xs raw m p t}
    (u : Understood s files args d xs raw m p) (chosen : Selects d t) :
    Knows p.settings d raw p.files m p.binding p.live t := by
  obtain ⟨_,opt,i,ps,start,offer,read,input,win,begin_,parts⟩ := chosen.world (own := p.binding.Own) (script u.asks) u.owns
  obtain ⟨same,bound⟩ := u.bound opt i ps offer read
  exact ⟨chosen,opt,i,ps,offer,read,input,same,bound,u.live opt i ps offer read,start,win,begin_,fun p mp => (parts p).mp mp⟩

private theorem members_read {r : Request} {j} (ok : prepare r = .ok j) : ∃ ms i ps a,
    archiveGroup r.regular.length r.archives .reference = .ok ms ∧
      decodeWith r.regular ms r.options .reference = .ok (i,ps,a) := by
  obtain ⟨_,made,_⟩ := bind_read ok
  unfold decodedJob at made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨ms,members,made⟩ := bind_read made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨_,read,_⟩ := bind_read made
  obtain ⟨⟨i,ps,a⟩,decoded,_⟩ := bind_read read
  exact ⟨ms,i,ps,a,members,decoded⟩

private theorem resolved_read {r : Request} {maps p} (ok : Boundaries.resolveWith r maps = .ok p) : ∃ ms i ps a,
    archiveGroup r.regular.length r.archives .reference = .ok ms ∧
      decodeWith r.regular ms r.options .reference = .ok (i,ps,a) := by
  unfold Boundaries.resolveWith at ok
  split at ok
  · rename_i made
    exact members_read made
  · obtain ⟨ms,members,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨⟨i,ps,a⟩,decoded,_⟩ := bind_read ok
    exact ⟨ms,i,ps,a,members,decoded⟩

/-- What the reference links, it reads without names of its own. -/
theorem readable_of {files args d} (asks : Asks files args d) (linked : Linked files args) : Readable d := by
  obtain ⟨b,ran⟩ := Option.isSome_iff_exists.mp linked
  obtain ⟨own,built,_⟩ := LinkReference.Equivalence.reference_link asks ran
  obtain ⟨mode,r,index,named⟩ := d
  cases mode with
  | runtime =>
    change Runtime.link r = .ok own at built
    obtain ⟨_,ready,_⟩ := bind_read built
    unfold Runtime.prepare at ready
    obtain ⟨_,input,_⟩ := bind_read ready
    unfold Runtime.input at input
    obtain ⟨_,_,input⟩ := bind_read input
    obtain ⟨ms,members,input⟩ := bind_read input
    dsimp only at input
    obtain ⟨_,_,input⟩ := bind_read input
    obtain ⟨_,read,_⟩ := bind_read input
    obtain ⟨⟨i,ps,a⟩,decoded,_⟩ := bind_read read
    exact ⟨i,ps,ms,a,members,decoded⟩
  | ordinary =>
    change Entities.link r = .ok own at built
    obtain ⟨_,found,_⟩ := bind_read built
    rcases (Entities.resolved found).2 with ⟨_,made,_⟩ | ⟨_,made,_⟩
    · obtain ⟨ms,i,ps,a,members,decoded⟩ := resolved_read made
      exact ⟨i,ps,ms,a,members,decoded⟩
    · unfold SectionBounds.provide at made
      split at made
      · cases made
      split at made
      case h_2 => cases made
      rename_i ms members
      split at made
      case h_2 => cases made
      rename_i i ps a decoded
      exact ⟨i,ps,ms,a,members,decoded⟩

theorem Decoded.reads {d : Demand} {own opt i ps} (named : Supplied d own opt) (read : Decoded d opt i ps)
    (free : ∀ i₀ ps₀, Decoded d d.request.options i₀ ps₀ → ∀ n, own n → ∀ t, LinkPlan.oracle i₀ (key n) = some t →
      Lost i₀ ps₀ t.sectionId ∨ ∀ p ∈ ps₀, p.block.id ≠ t.sectionId) : Broken.Reads d.reading d.request opt i ps := by
  obtain ⟨defs,hidden,rfl,reserved,names⟩ := named
  obtain ⟨ms,a,members,decoded⟩ := read
  exact ⟨ms,a,members,⟨defs,d.request.options.markers,hidden,rfl,fun x mem => ⟨reserved x mem,fun i₀ ps₀ a₀ read₀ =>
    free i₀ ps₀ ⟨ms,a₀,members,read₀⟩ _ ((names _).mpr ⟨x,mem,rfl⟩)⟩⟩,decoded⟩

theorem Decoded.plain {d : Demand} {i ps} (h : Broken.Reads d.reading d.request d.request.options i ps) :
    Decoded d d.request.options i ps := by
  obtain ⟨ms,a,members,_,decoded⟩ := h
  exact ⟨ms,a,members,decoded⟩

end BaldStage
