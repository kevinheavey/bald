import LinkReferenceTargets

/-! With --gc-sections, the sections that `__start_x` stands for are roots of the reference if live code uses the name. It finds
that code before it defines the names. So a root can look as if it came from nowhere. Here each one gets its reason. -/
namespace LinkReference.Named
open LinkObjects LinkPlan LinkResolve Relr.Elf
open SectionBounds (Edge)

/-- Why the reference keeps a section, when `es` are the names like `__start_x` that it defines. -/
inductive Reason (opt : LinkOptions) (s : Source) (start : Defn) (es : List Edge) : Nat → Prop
  | entry : Reason opt s start es start.sectionId
  | forced {n d} : n ∈ opt.forced → oracle s.input (key n.bytes) = some d → Reason opt s start es d.sectionId
  | retained {b} : b ∈ selected s → b.retain = true → Reason opt s start es b.id
  | named {e id} : e ∈ es → e.forced opt = true → id ∈ e.ids → Reason opt s start es id
  | edge {x y} : Reason opt s start es x → (x,y) ∈ edges s (oracle s.input) → Reason opt s start es y
  | bound {b e id} : Reason opt s start es b.id → b ∈ selected s → e ∈ es → e.use b = true → id ∈ e.ids → Reason opt s start es id

theorem Reason.options {opt opt' : LinkOptions} {s : Source} {start : Defn} {es : List Edge} {x : Nat} (same : opt'.forced = opt.forced)
    (h : Reason opt s start es x) : Reason opt' s start es x := by
  induction h with
  | entry => exact .entry
  | forced mem win => exact .forced (same ▸ mem) win
  | retained mem keep => exact .retained mem keep
  | named me force inside => exact .named me (by unfold Edge.forced at force ⊢; rwa [same]) inside
  | edge _ step ih => exact .edge ih step
  | bound _ mb me use inside ih => exact .bound ih mb me use inside

/-- Each reason is one for the marking of the reference, if it starts at what the names stand for. -/
theorem Reason.reached {opt : LinkOptions} {i : Input} {ps : List Part} {start : Defn} {es : List Edge}
    (hints : ∀ e ∈ es, ∀ id ∈ e.ids, id ∈ opt.hints.map Prod.fst) {x : Nat} (h : Reason opt (Broken.rooted true opt i ps start) start es x) :
    LinkResolve.Reach (Broken.rooted true opt i ps start).roots (edges (Broken.rooted true opt i ps start) (oracle i)) x := by
  have hint {e id} (me : e ∈ es) (inside : id ∈ e.ids) : id ∈ (Broken.rooted true opt i ps start).roots :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hints e me id inside)))
  induction h with
  | entry => exact .root (List.mem_append_left _ List.mem_cons_self)
  | @forced n d mem win =>
    refine .root (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨n,mem,?_⟩))))
    rw [lookup_oracle,show oracle i (key n.bytes) = some d from win]
    rfl
  | retained mem keep =>
    exact .root (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,keep⟩,rfl⟩)))
  | named me _ inside => exact .root (hint me inside)
  | edge _ step ih => exact .step ih step
  | bound _ _ me _ inside => exact .root (hint me inside)

/-- Without names like `__start_x`, every section has a reason anyway. -/
theorem reasons {opt : LinkOptions} {i : Input} {ps : List Part} {start : Defn} (script : opt.script = none) (markers : opt.markers = []) {x : Nat}
    (reached : LinkResolve.Reach (Broken.rooted true opt i ps start).roots (edges (Broken.rooted true opt i ps start) (oracle i)) x) :
    Reason opt (Broken.rooted true opt i ps start) start [] x := by
  induction reached with
  | step _ step ih => exact .edge ih step
  | @root x here =>
    rcases List.mem_append.mp here with here | here
    · rcases List.mem_cons.mp here with rfl | here
      · exact .entry
      rcases List.mem_append.mp here with here | here
      · obtain ⟨n,mem,eq⟩ := List.mem_filterMap.mp here
        obtain ⟨d,win,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact .forced mem (by rw [← lookup_oracle]; exact win)
      · simp [LinkOptions.hints,markers] at here
    · simp only [LinkOptions.scriptRoots,script,Option.bind_none,List.append_nil] at here
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp here
      obtain ⟨mem,keep⟩ := List.mem_filter.mp mem
      exact .retained mem keep

/-- The names that a choice adds. -/
def Choice.added (c : Choice) : List Assignment :=
  (if c.dynamic then [WeakDynamic.zero] else []) ++ (c.omitted.map SectionBounds.dormant ++ c.bounds.map SectionBounds.Binding.assignment) ++
    c.symbols.map fun s => ⟨s.name,c.value s,none⟩

theorem Choice.definitions (c : Choice) (r : Request) : (c.request r).options.definitions = r.options.definitions ++ c.added := by
  simp [Choice.request,supply,Choice.sections,SectionBounds.supply,WeakDynamic.supply,Choice.added,List.append_assoc]

section
variable {reg arc : List ByteArray} {opt opt' : LinkOptions} {i i' : Input} {ps ps' : List Part} {xs xs' : List Absolute} {start : Defn}

private theorem plain_rooted (script : opt.script = none) {b : Block} :
    b ∈ selected (Broken.rooted true opt i ps start) ↔ b ∈ ps.map Part.block ∧ b.object ∈ select i ∧ b.id ∉ discarded i := by
  simp [selected,belongs,Broken.rooted,LinkOptions.excluded,script]

/-- The second reading has the blocks of the first, except for the storage of COMMON symbols, which leads nowhere. -/
private theorem same_block (old : decodeWith reg arc opt .reference = .ok (i,ps,xs)) (new : decodeWith reg arc opt' .reference = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) (script : opt'.script = none) {b : Block}
    (mem : b ∈ ps.map Part.block) (live : b.object ∈ select i) (won : b.id ∉ discarded i) :
    b ∈ selected (Broken.rooted true opt' i' ps' start) ∨ ∃ c, b = (commonPart opt c).block := by
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
  rcases Targets.same_part new old slots.symm mp live with ⟨q,mq,same,there⟩ | ⟨c,eq⟩
  · refine .inl ((plain_rooted script).mpr ⟨List.mem_map.mpr ⟨q,mq,same⟩,there,?_⟩)
    rwa [Targets.same_discarded old new slots]
  · exact .inr ⟨c,eq⟩

end

/-- What a choice reads: its files are those without its names, and none of them defines one of these names. -/
theorem Resolves.fresh {r : Request} {c : Choice} {j : Job} (found : Resolves r c j) {ms i₀ ps₀ a₀} (members : r.members = .ok ms)
    (old : decodeWith r.regular ms r.options .reference = .ok (i₀,ps₀,a₀)) : (∀ a ∈ c.added, oracle i₀ a.defn.key = none) ∧
      ∀ {i ps xs}, decodeWith r.regular ms (c.request r).options .reference = .ok (i,ps,xs) →
        (select i).map Object.fileSlot = (select i₀).map Object.fileSlot := by
  obtain ⟨members₀,old',dynamic,names,membersm,mid,slotsm,bases,symbols,done,slots⟩ := found
  cases members.symm.trans members₀
  cases members.symm.trans membersm
  cases old.symm.trans old'
  dsimp only at names
  obtain ⟨enabled,omitted⟩ := names
  refine ⟨fun a mem => ?_,fun {i ps xs} made => ?_⟩
  rotate_left
  · -- The job reads the files as `made` does.
    have input : j.source.input = i := by
      unfold decodedJob at done
      obtain ⟨_,_,done⟩ := bind_read done
      obtain ⟨ms',members',done⟩ := bind_read done
      obtain ⟨_,_,done⟩ := bind_read done
      obtain ⟨k,parsed,done⟩ := bind_read done
      obtain ⟨_,_,done⟩ := bind_read done
      cases done
      cases members.symm.trans members'
      obtain ⟨⟨i',ps',xs'⟩,new,pick⟩ := bind_read parsed
      cases made.symm.trans new
      exact (Targets.chosen pick).input
    exact input ▸ slots
  have undefined {k : Nat} {d : Defn} (win : oracle i₀ k = some d) : ∀ a ∈ c.added, a.defn.key ≠ k := by
    have none_ {k' : Nat} (h : (lookup i₀ k').isNone = true) : k' ≠ k := by
      rintro rfl
      rw [lookup_oracle,win] at h
      cases h
    have request {e : Edge} (h : e ∈ SectionBounds.requests r.options i₀ ps₀) : key e.name.bytes ≠ k := by
      unfold SectionBounds.requests at h
      have := (List.mem_filter.mp h).2
      simp only [Bool.and_eq_true] at this
      exact none_ this.2
    have active {e : Edge} (h : e ∈ SectionBounds.active r i₀ ps₀ (SectionBounds.requests r.options i₀ ps₀)) : key e.name.bytes ≠ k := by
      unfold SectionBounds.active at h
      split at h
      · exact request h
      · exact request (List.mem_filter.mp h).1
    have first : ∀ a ∈ (if c.dynamic then [WeakDynamic.zero] else []) ++
        (c.omitted.map SectionBounds.dormant ++ c.bounds.map SectionBounds.Binding.assignment), a.defn.key ≠ k := by
      intro a mem
      rcases List.mem_append.mp mem with mem | mem
      · split at mem
        · rename_i on
          rw [List.mem_singleton.mp mem]
          rw [dynamic] at on
          unfold WeakDynamic.missing at on
          simp only [Bool.and_eq_true] at on
          exact none_ on.1.2
        · cases mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨e,here,rfl⟩ := List.mem_map.mp mem
        rw [omitted] at here
        rcases List.mem_append.mp here with here | here
        · exact request (List.mem_filter.mp here).1
        · unfold SectionBounds.Absent.find at here
          split at here
          · cases here
          have := (List.mem_filter.mp here).2
          unfold SectionBounds.Absent.eligible at this
          simp only [Bool.and_eq_true] at this
          exact none_ this.1.1.1
      · obtain ⟨x,here,rfl⟩ := List.mem_map.mp mem
        have : x.edge ∈ c.bounds.map SectionBounds.Binding.edge := List.mem_map_of_mem here
        rw [enabled] at this
        exact active this
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact first a mem
    obtain ⟨s,here,rfl⟩ := List.mem_map.mp mem
    rw [symbols] at here
    unfold Boundaries.missing at here
    have := (List.mem_filter.mp here).2
    simp only [Bool.and_eq_true] at this
    have gone := this.2
    rintro (eq : key s.name.bytes = k)
    rw [eq,lookup_oracle,Targets.same_found old mid slotsm (added := (if c.dynamic then [WeakDynamic.zero] else []) ++
      (c.omitted.map SectionBounds.dormant ++ c.bounds.map SectionBounds.Binding.assignment))
      (by simp [Choice.sections,SectionBounds.supply,WeakDynamic.supply,List.append_assoc]) first,win] at gone
    cases gone
  cases win : oracle i₀ a.defn.key with
  | none => rfl
  | some d => exact absurd rfl (undefined win a mem)

theorem Resolves.reasons {r : Request} {c : Choice} {j : Job} (found : Resolves r c j) (gc : r.gc = true) (script : r.options.script = none)
    (markers : r.options.markers = []) {ms i ps xs start} (members : r.members = .ok ms)
    (made : decodeWith r.regular ms (c.request r).options .reference = .ok (i,ps,xs))
    (entry : oracle i (key r.options.start.bytes) = some start) {x : Nat}
    (reached : LinkResolve.Reach (Broken.rooted true (c.request r).options i ps start).roots
      (edges (Broken.rooted true (c.request r).options i ps start) (oracle i)) x) :
    Reason r.options (Broken.rooted true (c.request r).options i ps start) start (c.bounds.map SectionBounds.Binding.edge) x := by
  have found' := found
  obtain @⟨ms₀,i₀,ps₀,a₀,_,_,_,_,_,members₀,old,_,names,_,_,_,bases,_⟩ := found'
  cases members.symm.trans members₀
  dsimp only at names
  have enabled := names.1
  obtain ⟨none_,slots⟩ := found.fresh members old
  have slots := slots made
  have undefined {k : Nat} {d : Defn} (win : oracle i₀ k = some d) : ∀ a ∈ c.added, a.defn.key ≠ k := by
    rintro a mem rfl
    rw [none_ a mem] at win; cases win
  have same {k : Nat} {d : Defn} (win : oracle i₀ k = some d) : oracle i k = some d := by
    rw [Targets.same_found old made slots (c.definitions r) (undefined win)]
    exact win
  have script' : (c.request r).options.script = none := script
  have source : (Broken.rooted true (c.request r).options i ps start).input = i := rfl
  -- The code that the reference finds before it defines the names.
  let es := SectionBounds.requests r.options i₀ ps₀
  let s₀ : Source := ⟨i₀,ps₀.map Part.block,[],true,r.options.excluded i₀ ps₀⟩
  let s₁ : Source := {s₀ with roots := retainedRoots s₀ ++ r.options.scriptRoots s₀ ps₀}
  have alive {e : Edge} : e ∈ c.bounds.map SectionBounds.Binding.edge ↔ e ∈ es ∧ (e.forced r.options = true ∨
      ∃ b ∈ selected s₀, b.id ∈ SectionBounds.reached r.options s₁ es ∧ e.use b = true) := by
    rw [enabled]
    unfold SectionBounds.active
    simp only [gc,Bool.not_true,Bool.false_eq_true,ite_false,List.mem_filter,Bool.or_eq_true,List.any_eq_true,Std.HashSet.contains_ofList,
      List.contains_iff_mem,and_assoc]
    rfl
  have block {b : Block} (mem : b ∈ selected s₀) :
      b ∈ selected (Broken.rooted true (c.request r).options i ps start) ∨ ∃ x, b = (commonPart r.options x).block := by
    obtain ⟨mem,chosen⟩ := List.mem_filter.mp mem
    simp only [belongs,decide_eq_true_eq] at chosen
    exact same_block old made slots script' mem chosen.1 chosen.2.1
  have before {x : Nat} (h : x ∈ SectionBounds.reached r.options s₁ es) :
      Reason r.options (Broken.rooted true (c.request r).options i ps start) start (c.bounds.map SectionBounds.Binding.edge) x := by
    have all := h
    unfold SectionBounds.reached at all
    dsimp only at all
    rw [live_exact] at all
    clear h
    induction all with
    | root here =>
      rcases List.mem_append.mp here with here | here
      · rcases List.mem_append.mp here with here | here
        · have here : _ ∈ retainedRoots s₀ ++ r.options.scriptRoots s₀ ps₀ := here
          simp only [LinkOptions.scriptRoots,script,Option.bind_none,List.append_nil] at here
          obtain ⟨b,mem,rfl⟩ := List.mem_map.mp here
          obtain ⟨mem,keep⟩ := List.mem_filter.mp mem
          rcases block mem with mem | ⟨x,rfl⟩
          · exact .retained mem keep
          · cases keep
        · obtain ⟨n,mem,eq⟩ := List.mem_filterMap.mp here
          obtain ⟨d,win,rfl⟩ := Option.map_eq_some_iff.mp eq
          have win : oracle i₀ (key n.bytes) = some d := by rw [← lookup_oracle]; exact win
          rcases List.mem_cons.mp mem with rfl | mem
          · have := same win
            rw [entry] at this
            cases this
            exact .entry
          · exact .forced mem (same win)
      · obtain ⟨e,mem,inside⟩ := List.mem_flatMap.mp here
        obtain ⟨mem,force⟩ := List.mem_filter.mp mem
        exact .named (alive.mpr ⟨mem,.inl force⟩) force inside
    | @step x y way step ih =>
      have way : x ∈ SectionBounds.reached r.options s₁ es := (live_exact _ _ _).mpr way
      rcases List.mem_append.mp step with step | step
      · refine .edge ih ?_
        rcases List.mem_append.mp step with step | step
        · obtain ⟨b,mb,step⟩ := List.mem_flatMap.mp step
          obtain ⟨a,site,step⟩ := List.mem_filterMap.mp step
          rcases block mb with mb | ⟨_,rfl⟩
          case inr => cases site
          obtain ⟨d,win,step⟩ := Option.bind_eq_some_iff.mp step
          obtain ⟨k,named,win⟩ := Option.bind_eq_some_iff.mp win
          have win : oracle i₀ k = some d := by rw [← lookup_oracle]; exact win
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨b,mb,List.mem_filterMap.mpr ⟨a,site,?_⟩⟩)
          rw [named]
          exact Option.bind_eq_some_iff.mpr ⟨d,same win,step⟩
        rcases List.mem_append.mp step with step | step
        · obtain ⟨b,mb,k,mk,d,win,one,two⟩ := marker_edge.mp step
          rcases block mb with mb | ⟨_,rfl⟩
          case inr => cases mk
          have win : oracle i₀ k.key = some d := by rw [← lookup_oracle]; exact win
          exact List.mem_append_right _ (List.mem_append_left _ (marker_edge.mpr ⟨b,mb,k,mk,d,same win,one,two⟩))
        rcases List.mem_append.mp step with step | step
        · obtain ⟨b,mb,g,mg,more⟩ := group_edge.mp step
          rcases block mb with mb | ⟨_,rfl⟩
          case inr => cases mg
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (group_edge.mpr ⟨b,mb,g,mg,more⟩)))
        · obtain ⟨b,mb,link,at_⟩ := ordered_edge.mp step
          rcases block mb with mb | ⟨_,rfl⟩
          case inr => cases link
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (ordered_edge.mpr ⟨b,mb,link,at_⟩)))
      · obtain ⟨b,mb,step⟩ := List.mem_flatMap.mp step
        obtain ⟨e,me,step⟩ := List.mem_flatMap.mp step
        obtain ⟨id,inside,eq⟩ := List.mem_map.mp step
        cases eq
        obtain ⟨me,use⟩ := List.mem_filter.mp me
        have mb₀ : b ∈ selected s₀ := mb
        rcases block mb₀ with mb | ⟨_,rfl⟩
        case inr => cases use
        exact .bound ih mb (alive.mpr ⟨me,.inr ⟨b,mb₀,way,use⟩⟩) use inside
  -- Now the marking with the names.
  induction reached with
  | step _ step ih => exact .edge ih step
  | @root x here =>
    rcases List.mem_append.mp here with here | here
    · rcases List.mem_cons.mp here with rfl | here
      · exact .entry
      rcases List.mem_append.mp here with here | here
      · obtain ⟨n,mem,eq⟩ := List.mem_filterMap.mp here
        obtain ⟨d,win,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact .forced mem (by rw [← lookup_oracle]; exact win)
      · obtain ⟨⟨id,v⟩,mem,rfl⟩ := List.mem_map.mp here
        have mem := List.mem_eraseDups.mp mem
        obtain ⟨m,mm,mem⟩ := List.mem_flatMap.mp mem
        have mm : m ∈ c.symbols.filterMap Boundaries.marker? ++ (r.options.markers ++ c.bounds.map SectionBounds.Binding.marker) := mm
        rw [markers,List.nil_append] at mm
        rcases List.mem_append.mp mm with mm | mm
        · obtain ⟨s,_,eq⟩ := List.mem_filterMap.mp mm
          unfold Boundaries.marker? at eq
          split at eq <;> cases eq <;> cases mem
        obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mm
        have inside : id ∈ x.edge.ids := by rw [← bases x mx]; exact List.mem_map.mpr ⟨_,mem,rfl⟩
        have me : x.edge ∈ c.bounds.map SectionBounds.Binding.edge := List.mem_map_of_mem mx
        rcases (alive.mp me).2 with force | ⟨b,mb,way,use⟩
        · exact .named me force inside
        · rcases block mb with mb | ⟨_,rfl⟩
          case inr => cases use
          exact .bound (before way) mb me use inside
    · simp only [LinkOptions.scriptRoots,script',Option.bind_none,List.append_nil] at here
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp here
      obtain ⟨mem,keep⟩ := List.mem_filter.mp mem
      exact .retained mem keep

/-- What the names stand for are roots. -/
theorem Resolves.hints {r : Request} {c : Choice} {j : Job} (found : Resolves r c j) :
    ∀ e ∈ c.bounds.map SectionBounds.Binding.edge, ∀ id ∈ e.ids, id ∈ (c.request r).options.hints.map Prod.fst := by
  obtain ⟨_,_,_,_,_,_,_,bases,_,_,_⟩ := found
  intro e me id inside
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp me
  rw [← bases x mx] at inside
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp inside
  refine List.mem_map.mpr ⟨a,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x.marker,?_,ma⟩),rfl⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem mx))

#print axioms Resolves.fresh
#print axioms Resolves.reasons
#print axioms Resolves.hints
#print axioms reasons
#print axioms Reason.reached

end LinkReference.Named
