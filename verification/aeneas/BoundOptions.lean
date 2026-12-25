import BaldStageNames
import BaldStageSited
import LinkReferenceCommanded
import LiveSources

/-! Stage 81 for all options that the reference can end up with. They only add names of the linker itself. So a name keeps its
definition, or it is one that Bald defines or leaves undefined, too. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The same files, once with the options of the request and once with more definitions. -/
structure Extends (d : Demand) (opt : LinkOptions) (added : List Assignment) (i₀ : Input) (ps₀ : List Part) (i : Input) (ps : List Part) : Prop where
  first : Decoded d d.request.options i₀ ps₀
  second : Decoded d opt i ps
  slots : (select i).map Object.fileSlot = (select i₀).map Object.fileSlot
  more : opt.definitions = d.request.options.definitions ++ added

/-- Two readings with the same sections. -/
structure OneProgram (i : Input) (ps : List Part) (i' : Input) (ps' : List Part) : Prop where
  groups : discarded i' = discarded i
  parts : ∀ p ∈ ps, p.block.id % LinkIndex.stride ≠ inputCommon → ∃ q ∈ ps', q.block = p.block
  back : ∀ p ∈ ps', p.block.id % LinkIndex.stride ≠ inputCommon → ∃ q ∈ ps, q.block = p.block
  owners : ∀ p ∈ ps, ∀ id, p.block.linkOrder = some id → id % LinkIndex.stride < 2^32
  /-- Storage for COMMON symbols follows nothing. -/
  free : ∀ p ∈ ps, p.block.id % LinkIndex.stride = inputCommon → p.block.linkOrder = none

variable {d : Demand} {opt : LinkOptions} {added : List Assignment} {i₀ i : Input} {ps₀ ps : List Part}

private theorem storage {o : LinkOptions} {c : Common} : (commonPart o c).block.id % LinkIndex.stride = inputCommon := (LinkIndex.split (by decide)).2

private theorem owners {reg arc opt mode i ps xs} (static : Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) :
    (∀ p ∈ ps, ∀ id, p.block.linkOrder = some id → id % LinkIndex.stride < 2^32) ∧
      ∀ p ∈ ps, p.block.id % LinkIndex.stride = inputCommon → p.block.linkOrder = none := by
  refine ⟨fun p mp id link => ?_,fun p mp common => ?_⟩
  · rcases Sources.part_source static ok p mp with ⟨c,_,rfl⟩ | ⟨idx,b,f,s,_,from_⟩
    · cases link
    rw [from_.order,orderedOwner] at link
    split at link
    · cases link
    · rename_i flag
      have few := (tables from_.read).2.1
      have low := from_.owned (fun none_ => flag (by simp [none_]))
      rw [← Option.some.inj link]
      unfold LinkIndex.stride
      omega
  · rcases Sources.part_source static ok p mp with ⟨c,_,rfl⟩ | ⟨idx,b,f,s,_,from_⟩
    · rfl
    · exfalso
      obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp from_.here
      rw [Array.getElem?_toList] at at_
      have index := Edited.read_sections from_.read at_
      have lt := (Array.getElem?_eq_some_iff.mp at_).choose
      have few := (tables from_.read).2.1
      rw [from_.id] at common
      unfold LinkIndex.stride inputCommon at common
      omega

private theorem Extends.both (e : Extends d opt added i₀ ps₀ i ps) : ∃ ms xs ys,
    decodeWith d.request.regular ms d.request.options d.reading = .ok (i₀,ps₀,xs) ∧ decodeWith d.request.regular ms opt d.reading = .ok (i,ps,ys) := by
  obtain ⟨ms,xs,members,one⟩ := e.first.read
  obtain ⟨ms',ys,members',two⟩ := e.second.read
  obtain rfl := Except.ok.inj (members.symm.trans members')
  exact ⟨ms,xs,ys,one,two⟩

/-- Both readings have the same sections. -/
theorem Extends.alike (e : Extends d opt added i₀ ps₀ i ps) : OneProgram i₀ ps₀ i ps ∧ OneProgram i ps i₀ ps₀ := by
  obtain ⟨ms,xs,ys,one,two⟩ := e.both
  have static := reading_static d
  have there : ∀ p ∈ ps₀, p.block.id % LinkIndex.stride ≠ inputCommon → ∃ q ∈ ps, q.block = p.block := fun p mp own => by
    rcases Targets.same_part two one e.slots.symm mp (Targets.part_selected static one mp own) with ⟨q,mq,same,_⟩ | ⟨c,eq⟩
    · exact ⟨q,mq,same⟩
    · rw [eq] at own; exact absurd storage own
  have back : ∀ p ∈ ps, p.block.id % LinkIndex.stride ≠ inputCommon → ∃ q ∈ ps₀, q.block = p.block := fun p mp own => by
    rcases Targets.same_part one two e.slots mp (Targets.part_selected static two mp own) with ⟨q,mq,same,_⟩ | ⟨c,eq⟩
    · exact ⟨q,mq,same⟩
    · rw [eq] at own; exact absurd storage own
  have groups := Targets.same_discarded one two e.slots
  exact ⟨⟨groups,there,back,(owners static one).1,(owners static one).2⟩,⟨groups.symm,back,there,(owners static two).1,(owners static two).2⟩⟩

theorem OneProgram.lost {i' ps'} (a : OneProgram i ps i' ps') {id : Nat} (lost : Lost i ps id) : Lost i' ps' id := by
  have moved {p : Part} (mp : p ∈ ps) {o : Nat} (link : p.block.linkOrder = some o) : ∃ q ∈ ps', q.block = p.block :=
    a.parts p mp fun common => by rw [a.free p mp common] at link; cases link
  induction lost with
  | group gone => exact .group (a.groups ▸ gone)
  | follower mp link _ ih =>
    obtain ⟨q,mq,same⟩ := moved mp link
    exact same ▸ .follower mq (same ▸ link) ih
  | @orphan p o mp link away =>
    obtain ⟨q,mq,same⟩ := moved mp link
    refine same ▸ .orphan mq (same ▸ link) fun r mr eq => ?_
    obtain ⟨r',mr',same'⟩ := a.back r mr (by
      have := a.owners p mp o link
      rw [eq]; unfold inputCommon; omega)
    exact away r' mr' (same' ▸ eq)

theorem OneProgram.unplaced {i' ps'} (a : OneProgram i ps i' ps') {t : Defn} (h : Unplaced i ps t) : Unplaced i' ps' t := by
  rcases h with lost | ⟨low,some_,away⟩
  · exact .inl (a.lost lost)
  · refine .inr ⟨low,some_,fun p mp eq => ?_⟩
    obtain ⟨q,mq,same⟩ := a.back p mp (by rw [eq]; unfold inputCommon; omega)
    exact away q mq (same ▸ eq)

/-- A name that got no new definition. -/
def Kept (added : List Assignment) (n : List Nat) : Prop := ∀ a ∈ added, a.defn.key ≠ key n

theorem Extends.winner (e : Extends d opt added i₀ ps₀ i ps) {n : List Nat} (kept : Kept added n) : oracle i (key n) = oracle i₀ (key n) := by
  obtain ⟨ms,xs,ys,one,two⟩ := e.both
  exact Targets.same_found one two e.slots e.more kept (reading_static d)

/-- If the program has the section of such a name, it has it without the added names, too. -/
theorem Extends.seat (e : Extends d opt added i₀ ps₀ i ps) {n : List Nat} {t : Defn} (win : oracle i₀ (key n) = some t)
    (away : ∀ p ∈ ps₀, p.block.id ≠ t.sectionId) : ∀ p ∈ ps, p.block.id ≠ t.sectionId := by
  intro p mp eq
  obtain ⟨ms,xs,ys,one,two⟩ := e.both
  have static := reading_static d
  by_cases common : t.sectionId % LinkIndex.stride = inputCommon
  · obtain ⟨c,mc,rfl⟩ := Targets.common_defn static one win common
    exact away _ ((Targets.common_part one static).mpr ⟨c,mc,rfl⟩).1 rfl
  · obtain ⟨q,mq,same⟩ := e.alike.2.parts p mp (eq ▸ common)
    exact away q mq (same ▸ eq)

/-- The same definition counts for a name that got no new one. -/
theorem SameDefinition.extend {us : List (Parsed σ)} {m : Match} (e : Extends d opt added i₀ ps₀ i ps) {n : List Nat} (kept : Kept added n)
    {x : bald_resolve_types.Definition} (same : SameDefinition us m i₀ ps₀ n x) : SameDefinition us m i ps n x := by
  have win := e.winner kept
  cases x with
  | Section s => obtain ⟨t,some_,stands⟩ := same; exact ⟨t,win.trans some_,stands⟩
  | Common size align =>
    obtain ⟨t,some_,value,size_,own,p,mp,id,rest⟩ := same
    refine ⟨t,win.trans some_,value,size_,own,?_⟩
    obtain ⟨ms,xs,ys,one,two⟩ := e.both
    have common : t.sectionId % LinkIndex.stride = inputCommon := by rw [own]; unfold LinkIndex.stride inputCommon; omega
    obtain ⟨c,mc,rfl⟩ := (Targets.common_part one (reading_static d)).mp ⟨mp,id ▸ common⟩
    have named : c.key = key n := by
      have : LinkIndex.inputCommon + LinkIndex.stride * c.key = LinkIndex.inputCommon + LinkIndex.stride * key n := id.trans own
      unfold LinkIndex.stride at this
      omega
    have there := (Targets.same_storage one two e.slots e.more (c := c) (fun a ma => named ▸ kept a ma) (reading_static d)).mpr mc
    exact ⟨_,((Targets.common_part two (reading_static d)).mpr ⟨c,there,rfl⟩).1,id,rest⟩
  | Absolute value a b c =>
    obtain ⟨t,some_,value_,away⟩ := same
    exact ⟨t,win.trans some_,value_,e.seat some_ away⟩
  | LinkerDefined => exact fun t some_ => e.seat (win ▸ some_) (same t (win ▸ some_))
  | WeakUndef | DeferredUndef | Dynamic | DiscardedCommon =>
    exact fun t some_ => ⟨(same t (win ▸ some_)).1,e.seat (win ▸ some_) (same t (win ▸ some_)).2⟩

theorem Extends.remains (e : Extends d opt added i₀ ps₀ i ps) {n : List Nat} (kept : Kept added n) {t : Defn} :
    Remains i ps n t ↔ Remains i₀ ps₀ n t := by
  obtain ⟨ms,xs,ys,one,two⟩ := e.both
  obtain ⟨rest,left,right⟩ := Targets.same_lists one two e.slots (reading_static d)
  have place : Unplaced i ps t ↔ Unplaced i₀ ps₀ t := ⟨e.alike.2.unplaced,e.alike.1.unplaced⟩
  unfold Remains
  rw [left,right,place]
  refine and_congr_left fun ⟨named,_⟩ => ?_
  constructor <;> rintro ⟨o,mo,mt⟩ <;> rcases List.mem_cons.mp mo with rfl | mo
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mt
    rw [e.more] at ma
    rcases List.mem_append.mp ma with ma | ma
    · exact ⟨_,List.mem_cons_self,List.mem_map_of_mem ma⟩
    · exact absurd named (kept a ma)
  · exact ⟨o,List.mem_cons_of_mem _ mo,mt⟩
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mt
    refine ⟨_,List.mem_cons_self,List.mem_map_of_mem ?_⟩
    rw [e.more]; exact List.mem_append_left _ ma
  · exact ⟨o,List.mem_cons_of_mem _ mo,mt⟩

theorem Passes.extend {us : List (Parsed σ)} {m : Match} (e : Extends d opt added i₀ ps₀ i ps) {n : List Nat} (kept : Kept added n)
    {x : bald_resolve_types.Definition} (same : Passes us m i₀ ps₀ n x) : Passes us m i ps n x := by
  obtain ⟨t,some_,gone,other⟩ := same
  refine ⟨t,(e.winner kept).trans some_,e.alike.1.unplaced gone,fun s is => ?_⟩
  obtain ⟨r,mr,stands,strong⟩ := other s is
  exact ⟨r,(e.remains kept).mpr mr,stands,fun r' mr' => strong r' ((e.remains kept).mp mr')⟩

/-- The table of Bald's names has each name once, and the global of a symbol has its name. -/
structure Spelt (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (d : Demand) (b : Binding σ) : Prop where
  once : ∀ g ∈ b.globals, ∀ h ∈ b.globals, ∀ x y, bald_resolve_types.Global.impl.name g = .ok x → bald_resolve_types.Global.impl.name h = .ok y →
    x.val.map (·.val) = y.val.map (·.val) → g = h
  spelt : ∀ file sym s g, SameUse d raw m file sym s → s.binding ≠ 0 → b.of us file sym = some g →
    g ∈ b.globals ∧ ∃ x, bald_resolve_types.Global.impl.name g = .ok x ∧ x.val.map (·.val) = s.name
  few : ∀ u ∈ us, u.file.sections.val.length ≤ 2^32
  small : ∀ file sec, sec < 2^32 → m.place file sec < 2^32

/-- **`Bound` for the options of the request gives it for all others that the reference can end up with.** Each added name is one
that Bald defines itself, or has the value zero and no other definition. -/
theorem Bound.extend {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} (e : Extends d opt added i₀ ps₀ i ps)
    (bound : Bound d raw us m b d.request.options i₀ ps₀) (spelt : Spelt raw us m d b)
    (simple : ∀ o ∈ select i, o.linkonce.entries = []) (simple₀ : ∀ o ∈ select i₀, o.linkonce.entries = [])
    (fresh : ∀ a ∈ added, b.Own a.name.bytes ∨ a.value = 0 ∧ oracle i₀ (key a.name.bytes) = none)
    (gone : ∀ g ∈ b.globals, (g.def = .WeakUndef ∨ g.def = .DeferredUndef) → ∀ s, bald_resolve_types.Global.impl.name g = .ok s →
      ∀ t, oracle i₀ (key (s.val.map (·.val))) = some t → Unplaced i₀ ps₀ t) :
    Bound d raw us m b opt i ps := by
  obtain ⟨ms,xs,ys,one,two⟩ := e.both
  have static := reading_static d
  have kept_or (n : List Nat) (short : ∀ c ∈ n, c < 256) : Kept added n ∨ ∃ a ∈ added, a.name.bytes = n := by
    by_cases h : ∃ a ∈ added, a.name.bytes = n
    · exact .inr h
    · exact .inl fun a ma eq => h ⟨a,ma,key_unique a.name.small short eq⟩
  -- The program has no section for a name that the command defines.
  have constant {a : Assignment} (ma : a ∈ added) {t : Defn} (win : oracle i (key a.name.bytes) = some t) :
      (∀ p ∈ ps, p.block.id ≠ t.sectionId) ∧ (¬b.Own a.name.bytes → t.value = 0) := by
    obtain ⟨c,mc,same,won⟩ := Targets.commanded_some static two simple (e.more ▸ List.mem_append_right _ ma)
    obtain rfl := Option.some.inj (won.symm.trans win)
    refine ⟨fun p mp eq => ((Targets.read static two).parts p mp).1.1 eq,fun other => ?_⟩
    rw [e.more] at mc
    rcases List.mem_append.mp mc with mc | mc
    · obtain ⟨_,_,_,won'⟩ := Targets.commanded_some static one simple₀ mc
      rcases fresh a ma with own | ⟨_,none_⟩
      · exact absurd own other
      · rw [same,none_] at won'; cases won'
    · rcases fresh c mc with own | ⟨zero,_⟩
      · exact absurd (same ▸ own) other
      · exact zero
  refine ⟨fun file sym s use global => ?_,fun given g mg undef s named t win => ?_,fun n own t win => ?_,fun file sec u at_ inside part => ?_⟩
  · obtain ⟨g,of,same⟩ := bound.names file sym s use global
    refine ⟨g,of,?_⟩
    obtain ⟨mg,x,nx,called⟩ := spelt.spelt file sym s g use global of
    have short : ∀ c ∈ s.name, c < 256 := by
      rw [← called]; intro c mc
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mc
      exact y.hBounds
    rcases kept_or s.name short with kept | ⟨a,ma,is⟩
    · exact same.imp (.extend e kept) (.extend e kept)
    left
    by_cases own : b.Own a.name.bytes
    · obtain ⟨h,mh,def_,y,ny,eq⟩ := own
      obtain rfl := spelt.once g mg h mh x y nx ny (by rw [called,← is,eq])
      rw [def_]
      exact fun t win => (constant ma (is ▸ win)).1
    · obtain ⟨_,none_⟩ := (fresh a ma).resolve_left own
      rw [is] at none_
      have zero : ∀ t, oracle i (key s.name) = some t → t.value = 0 ∧ ∀ p ∈ ps, p.block.id ≠ t.sectionId := fun t win =>
        ⟨(constant ma (is ▸ win)).2 own,(constant ma (is ▸ win)).1⟩
      rcases same with same | ⟨t,some_,_⟩
      · cases def_ : g.def with
        | Section _ | Common _ _ | Absolute _ _ _ _ =>
          rw [def_] at same
          obtain ⟨t,some_,_⟩ := same
          rw [none_] at some_; cases some_
        | LinkerDefined => exact fun t win => (zero t win).2
        | WeakUndef | DeferredUndef | Dynamic | DiscardedCommon => exact zero
      · rw [none_] at some_; cases some_
  · have short : ∀ c ∈ s.val.map (·.val), c < 256 := by
      intro c mc
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mc
      exact y.hBounds
    rcases kept_or _ short with kept | ⟨a,ma,is⟩
    · exact e.alike.1.unplaced (gone g mg undef s named t ((e.winner kept).symm.trans win))
    · exfalso
      obtain ⟨defs,hidden,eq,_,own⟩ := given
      have same : added = defs := by
        have := e.more; rw [eq] at this; exact (List.append_cancel_left this).symm
      obtain ⟨h,mh,def_,y,ny,eq'⟩ := (own a.name.bytes).mpr ⟨a,same ▸ ma,rfl⟩
      obtain rfl := spelt.once g mg h mh s y named ny (by rw [← is,eq'])
      rcases undef with u | u <;> rw [def_] at u <;> cases u
  · have short : ∀ c ∈ n, c < 256 := by
      obtain ⟨_,_,_,y,_,eq⟩ := own
      rw [eq]; intro c mc
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mc
      exact y.hBounds
    rcases kept_or n short with kept | ⟨a,ma,rfl⟩
    · have win₀ := (e.winner kept).symm.trans win
      exact (bound.own n own t win₀).imp e.alike.1.lost (e.seat win₀)
    · exact .inr (constant ma win).1
  · have low : (m.section file sec) % LinkIndex.stride ≠ inputCommon := by
      have := spelt.small file sec (Nat.lt_of_lt_of_le inside (spelt.few u (List.mem_of_getElem? at_)))
      unfold Match.section LinkIndex.stride inputCommon
      omega
    obtain ⟨p,mp,id⟩ := part
    obtain ⟨q,mq,same⟩ := e.alike.2.parts p mp (id ▸ low)
    obtain ⟨one_,two_⟩ := bound.groups file sec u at_ inside ⟨q,mq,by rw [same]; exact id⟩
    exact ⟨fun h => one_ (e.alike.1.groups ▸ h),fun h => e.alike.1.lost (two_ h)⟩

/-- **Stage 81's claim for the options of the request gives it for all that the reference can end up with.** For the names that
Bald supplies, this assumes that they change neither the archive members nor their order. -/
theorem Bound.offers {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} (first : Decoded d d.request.options i₀ ps₀)
    (bound : Bound d raw us m b d.request.options i₀ ps₀) (spelt : Spelt raw us m d b)
    (simple : ∀ o ∈ select i₀, o.linkonce.entries = [])
    (gone : ∀ g ∈ b.globals, (g.def = .WeakUndef ∨ g.def = .DeferredUndef) → ∀ s, bald_resolve_types.Global.impl.name g = .ok s →
      ∀ t, oracle i₀ (key (s.val.map (·.val))) = some t → Unplaced i₀ ps₀ t)
    (steady : ∀ opt i ps, Supplied d b.Own opt → Decoded d opt i ps → (select i).map Object.fileSlot = (select i₀).map Object.fileSlot) :
    ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Bound d raw us m b opt i ps := by
  intro opt i ps offer second
  have finish {added : List Assignment} (e : Extends d opt added i₀ ps₀ i ps)
      (fresh : ∀ a ∈ added, b.Own a.name.bytes ∨ a.value = 0 ∧ oracle i₀ (key a.name.bytes) = none) : Bound d raw us m b opt i ps := by
    refine bound.extend e spelt ?_ simple fresh gone
    obtain ⟨ms,xs,ys,one,two⟩ := e.both
    obtain ⟨rest,left,right⟩ := Targets.same_lists one two e.slots (reading_static d)
    intro o mo
    rw [right] at mo
    rcases List.mem_cons.mp mo with rfl | mo
    · rfl
    · exact simple o (left ▸ List.mem_cons_of_mem _ mo)
  cases offer with
  | plain =>
    obtain ⟨ms,xs,members,one⟩ := first.read
    obtain ⟨ms',xs',members',two⟩ := second.read
    obtain rfl := Except.ok.inj (members.symm.trans members')
    cases one.symm.trans two
    exact bound
  | @chosen c j mode found backed =>
    obtain ⟨ms,xs,members,one⟩ := first.read
    obtain ⟨ms',xs',members',two⟩ := second.read
    obtain rfl := Except.ok.inj (members.symm.trans members')
    have reading : d.reading = .reference := by simp [Equivalence.Demand.reading,mode]
    rw [reading] at members one two
    obtain ⟨none_,slots⟩ := found.fresh members one
    refine finish ⟨first,second,slots two,c.definitions d.request⟩ fun a ma => ?_
    by_cases zero : a.value = 0
    · exact .inr ⟨zero,none_ a ma⟩
    · exact .inl (backed a ma zero)
  | supplied given =>
    have slots := steady opt i ps given second
    obtain ⟨defs,hidden,rfl,_,own⟩ := given
    exact finish (added := defs) ⟨first,second,slots,rfl⟩ fun a ma => .inl ((own a.name.bytes).mpr ⟨a,ma,rfl⟩)

#print axioms Bound.extend
#print axioms Bound.offers
end BaldStage
