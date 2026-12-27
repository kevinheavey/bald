import LinkReferenceLoading

/-! Recover the input file, section, and row table of a live contribution.
The equality of retained blocks is an equality of lists, including order. -/
namespace LinkObjects
open LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

theorem checked {b : Bool} {reason : String} {u : Unit} (ok : need b reason = .ok u) :
    b = true := by
  cases b <;> simp_all [need]

theorem read_map {α β : Type} {xs : List α} {f : α → ResultOf β} {ys : List β}
    (ok : xs.mapM f = .ok ys) (b : β) :
    b ∈ ys ↔ ∃ a ∈ xs, f a = .ok b := by
  induction xs generalizing ys with
  | nil => simp [pure,Except.pure] at ok; simp [ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,rest⟩ := bind_read ok
    obtain ⟨zs,tail,h⟩ := bind_read rest
    change Except.ok (ε := String) (y :: zs) = _ at h
    cases h
    simp [ih tail,hy,eq_comm]

theorem read_all {α β : Type} {xs : List α} {f : α → ResultOf β} {ys : List β}
    (ok : xs.mapM f = .ok ys) : ∀ a ∈ xs, ∃ b ∈ ys, f a = .ok b := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,rest⟩ := bind_read ok
    obtain ⟨zs,tail,h⟩ := bind_read rest
    change Except.ok (ε := String) (y :: zs) = _ at h
    cases h
    refine List.forall_mem_cons.mpr ⟨⟨y,by simp,hy⟩,?_⟩
    intro a m
    obtain ⟨b,mh,read⟩ := ih tail a m
    exact ⟨b,List.mem_cons_of_mem _ mh,read⟩

theorem input_extent {b f} (ok : readInfoAs 8 1 b = .ok f) {s} (sec : s ∈ f.sections.toList)
    (kind : s.kind ≠ 0) : 0 < s.index ∧ (s.kind = 8 ∨ s.start + s.size ≤ b.size) := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,bounds,more⟩ := bind_read more
  have h := checked bounds
  simp only [show (8 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at more
  suffices s ∈ ((List.range (sectionCount b)).toArray.map fun i =>
      readSection b 8 i (number b 40 8+i*64)).toList by
    have test := List.all_eq_true.mp h s this
    split at test
    · simp [kind] at test
    · rename_i pos
      simp at pos test
      exact ⟨Nat.pos_of_ne_zero pos,test.2⟩
  split at more
  · obtain ⟨_,_,final⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at final
    subst f
    exact sec
  split at more
  case h_2 => cases more
  split at more
  case h_2 => cases more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,final⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at final
  subst f
  exact sec

theorem extent {b f} (ok : readInfoAs 8 1 b = .ok f) {s} (sec : s ∈ f.sections.toList)
    (kind : s.kind = 1 ∨ s.kind = 4 ∨ s.kind = 17) : s.start + s.size ≤ b.size := by
  have h := (input_extent ok sec (by omega)).2
  omega

def Origin (inputs : List ByteArray) (p : Part) (idx : Nat) (b : ByteArray)
    (f : FileInfo) (s : Section) :=
  inputs[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ s ∈ f.sections.toList ∧
  p.block.id = s.index + LinkIndex.stride * idx ∧ p.size = s.size ∧ p.flags = s.flags ∧
  (if p.zeroFill then s.kind = 8 else LinkArrays.initialized s.kind) ∧
  (∃ md, metadata idx b .reference f = .ok md ∧
    ∃ cs q, readPart idx b .reference f md s = .ok (some (q,[])) ∧ p = Part.realign cs q) ∧
  sitesOf .reference idx b f s p.block.id = .ok (p.block.sites,[])

private theorem part_origin {idx b f md s p} (rules : List Relr.Dynamic.Script.Command)
    (parsed : metadata idx b .reference f = .ok md)
    (ok : readPart idx b .reference f md s = .ok (some (p,[]))) :
    p.block.id = s.index + LinkIndex.stride * idx ∧ p.size = s.size ∧ p.flags = s.flags ∧
    (if p.zeroFill then s.kind = 8 else LinkArrays.initialized s.kind) ∧
    (∃ md, metadata idx b .reference f = .ok md ∧
      ∃ cs q, readPart idx b .reference f md s = .ok (some (q,[])) ∧
        Part.realign rules p = Part.realign cs q) ∧
    sitesOf .reference idx b f s p.block.id = .ok (p.block.sites,[]) := by
  have original := ok
  unfold readPart partFrom at ok
  split at ok
  · simp [pure,Except.pure] at ok
  obtain ⟨name,_,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,types,more⟩ := bind_read next
  obtain ⟨⟨sites,sizes⟩,read,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  have ht := checked types
  simp [show (ReadMode.reference == .runtime) = false by rfl,
    show (ReadMode.reference == .picRuntime) = false by rfl,
    show (ReadMode.reference == .pic) = false by rfl,LinkArrays.valid,LinkArrays.isArray] at ht
  refine ⟨rfl,rfl,rfl,?_,⟨md,parsed,rules,_,original,rfl⟩,read⟩
  simp [LinkArrays.initialized]
  omega

private theorem part_present {idx b f md s x}
    (ok : readPart idx b .reference f md s = .ok x)
    (nonempty : 0 < s.size) (allocated : s.flags &&& 2 ≠ 0)
    (included : excluded s = false) (payload : s.kind ≠ 7 ∨ s.flags ≠ 2 ∨ specialNote b f s = false) :
    ∃ p, x = some p := by
  unfold readPart partFrom at ok
  split at ok
  · rename_i h
    rcases payload with kind | flags | ordinary <;> simp_all [Nat.ne_of_gt nonempty]
  obtain ⟨_,_,next⟩ := bind_read ok
  split at next
  · rename_i wrong
    simp [show (ReadMode.reference == .certificate) = false from rfl] at wrong
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨sites,sizes⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq] at h
  exact ⟨_,h.symm⟩

theorem unit_parts {idx b u} (ok : unitFile idx b .reference = .ok u) :
    ∃ f md, readInfoAs 8 1 b = .ok f ∧ metadata idx b .reference f = .ok md ∧ u.object = md.object ∧
      (∀ p ∈ u.parts, ∃ s ∈ f.sections.toList,
        readPart idx b .reference f md s = .ok (some (p,[]))) ∧
      ∀ s ∈ f.sections.toList, 0 < s.size → s.flags &&& 2 ≠ 0 → excluded s = false →
        (s.kind ≠ 7 ∨ s.flags ≠ 2 ∨ specialNote b f s = false) →
        ∃ p ∈ u.parts, readPart idx b .reference f md s = .ok (some (p,[])) := by
  obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
  obtain ⟨_,only,h⟩ := bind_read rest
  change Except.ok (ε := String) unit = _ at h
  cases h
  obtain ⟨f,parsed,rest⟩ := bind_read read
  obtain ⟨md,context,rest⟩ := bind_read rest
  obtain ⟨rows,mapped,h⟩ := bind_read rest
  simp only [show (ReadMode.reference == .picRuntime) = false from rfl,Bool.false_eq_true,ite_false,
    pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  have empty := checked only
  simp at empty
  refine ⟨f,md,parsed,context,rfl,?_,?_⟩
  · intro p mem
    obtain ⟨⟨p,extra⟩,m,rfl⟩ := List.mem_map.mp mem
    have no : extra = [] := empty p extra (by simpa using m)
    subst extra
    exact (read_map mapped _).mp (by simpa using m : some (p,[]) ∈ rows)
  · intro s m length allocated included payload
    obtain ⟨x,xm,read⟩ := read_all mapped s m
    obtain ⟨⟨p,extra⟩,rfl⟩ := part_present read length allocated included payload
    have no : extra = [] := empty p extra xm
    subst extra
    exact ⟨p,List.mem_map.mpr ⟨(p,[]),by simpa using xm,rfl⟩,read⟩

/-- Every nonempty allocated payload outside SHF_EXCLUDE from a
selected file is represented before COMDAT selection and section GC. SHT_NOTE records are
accounted for in Declarations.properties instead. Retention depends only
on selection, group membership, script exclusions and the live-section graph. -/
def Accounted (inputs : List ByteArray) (j : Job) :=
  ∀ (idx : Nat) (b : ByteArray), inputs[idx]? = some b →
    ∃ f, readInfoAs 8 1 b = .ok f ∧
      (some idx ∈ (select j.source.input).map Object.fileSlot →
      ∀ s ∈ f.sections.toList, 0 < s.size → s.flags &&& 2 ≠ 0 → excluded s = false →
        (s.kind ≠ 7 ∨ s.flags ≠ 2 ∨ specialNote b f s = false) →
        ∃ p, Origin inputs p idx b f s ∧ p.block ∈ j.source.blocks ∧
          (p ∈ j.parts ↔ p.block ∈ kept j.source (oracle j.source.input)))

/-- Each live file input comes from a raw decoded section and the
same ordered list of rules. In particular there are no per-occurrence
choices of SUBALIGN, even for identical section names or contents. -/
theorem parse_adjusted {reg arc gc opt j}
    (ok : parseWith reg arc gc opt .reference = .ok j) :
    j.parts.map Part.block = kept j.source (oracle j.source.input) ∧
    Accounted (reg ++ arc) j ∧
    ∀ p ∈ j.parts, Allocated j p ∨ ∃ idx b f s, Origin (reg ++ arc) p idx b f s ∧
      ∃ md q, metadata idx b .reference f = .ok md ∧
        readPart idx b .reference f md s = .ok (some (q,[])) ∧
        p = Part.realign (j.options.subRules j.source.input) q := by
  obtain ⟨⟨i,parts,absolute⟩,read,rest⟩ := bind_read ok
  obtain ⟨units,loaded,more⟩ := bind_read read
  obtain ⟨live,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  have eq := assembled.2.1
  rw [assembled.1] at eq
  subst parts
  dsimp only [selectParts,LinkResolve.winners,keptBy] at rest
  split at rest
  case h_2 => cases rest
  obtain ⟨_,_,next⟩ := bind_read rest
  obtain ⟨_,_,extra⟩ := bind_read next
  obtain ⟨_,_,h⟩ := bind_read extra
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  refine ⟨by simp [kept,selected,← lookup_oracle,List.filter_map],?_,?_⟩
  · intro idx b member
    rw [assembled.1] at active
    obtain ⟨u,um,parsed⟩ := read_all mapped (idx,b) (List.mk_mem_indexed_iff_getElem?.mpr member)
    obtain ⟨f,_,file,_,_,_,full,_⟩ := input_facts parsed
    refine ⟨f,file,?_⟩
    intro chosen s m len allocated included payload
    obtain ⟨_,md,same,metadataOk,_,_,complete⟩ := unit_parts (full (active idx chosen))
    rw [file] at same
    cases same
    obtain ⟨p,mem,raw⟩ := complete s m len allocated included payload
    have all : p ∈ units.flatMap UnitFile.parts := List.mem_flatMap.mpr ⟨u,um,mem⟩
    have adjusted := List.mem_map_of_mem (f := Part.realign (opt.subRules i)) all
    have inPlan := List.mem_append_left ((allocations (unmasked i)).map (commonPart opt)) adjusted
    have block := List.mem_map_of_mem (f := Part.block) inPlan
    refine ⟨_,⟨member,file,m,part_origin (opt.subRules i) metadataOk raw⟩,block,?_⟩
    simp only [kept,selected,← lookup_oracle,List.mem_filter,Function.comp_apply,inPlan,block]
  · intro p m
    rcases List.mem_append.mp (List.mem_filter.mp (List.mem_filter.mp m).1).1 with orig | common
    case inr =>
      obtain ⟨c,yes,rfl⟩ := List.mem_map.mp common
      exact .inl ⟨c,yes,rfl⟩
    right
    obtain ⟨q,origin,rfl⟩ := List.mem_map.mp orig
    obtain ⟨u,um,present⟩ := List.mem_flatMap.mp origin
    obtain ⟨⟨idx,b⟩,orig,parsed⟩ := (read_map mapped _).mp um
    obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
    have take : live idx = true := by
      cases h : live idx with
      | false => rw [empty h] at present; contradiction
      | true => rfl
    obtain ⟨f,md,file,metadataOk,_,sound,_⟩ := unit_parts (full take)
    obtain ⟨s,sm,raw⟩ := sound q present
    exact ⟨idx,b,f,s,⟨List.mk_mem_indexed_iff_getElem?.mp orig,file,sm,
      part_origin (opt.subRules i) metadataOk raw⟩,md,q,metadataOk,raw,rfl⟩

theorem parse_origin {reg arc gc opt j}
    (ok : parseWith reg arc gc opt .reference = .ok j) :
    j.parts.map Part.block = kept j.source (oracle j.source.input) ∧
    Accounted (reg ++ arc) j ∧
    ∀ p ∈ j.parts, Allocated j p ∨ ∃ idx b f s, Origin (reg ++ arc) p idx b f s := by
  obtain ⟨blocks,accounted,parts⟩ := parse_adjusted ok
  refine ⟨blocks,accounted,?_⟩
  intro p h
  rcases parts p h with alloc | ⟨i,b,f,s,source,_⟩
  · exact .inl alloc
  exact .inr ⟨i,b,f,s,source⟩

/-- The command, selected entry and GC roots are all recoverable from
the successful parse, before any output bytes are constructed. -/
structure Plan (reg arc : List ByteArray) (opt : LinkOptions) (gc : Bool) (j : Job) : Prop where
  inputs : ∃ parts, decodeWith reg arc opt .reference = .ok (j.source.input, parts, j.absolute)
  options : j.options = opt
  sound : Sound j.source.input
  entry : lookup j.source.input (key opt.start.bytes) = some j.start
  gcMode : j.source.gc = gc
  roots : ∀ {ps}, decodeWith reg arc opt .reference = .ok (j.source.input,ps,j.absolute) →
    j.source.roots = opt.roots j.source.input j.start ++
      (retainedRoots j.source ++ opt.scriptRoots j.source ps) ∧
    j.parts = (ps.filter (belongs j.source ∘ Part.block)).filter
      (reachable j.source (lookup j.source.input) ∘ Part.block)
  placed : ∀ id ∈ j.source.roots, id = 0 ∨
    id ∈ (kept j.source (lookup j.source.input)).map Block.id ∨
    ∃ c ∈ j.absolute, c.defn.sectionId = id
  owner : ∀ p ∈ j.parts, ∀ id, p.block.linkOrder = some id →
    id ∈ (kept j.source (lookup j.source.input)).map Block.id

theorem parsed_plan {reg arc gc opt j} (ok : parseWith reg arc gc opt .reference = .ok j) :
    Plan reg arc opt gc j := by
  obtain ⟨⟨i,parts,absolute⟩,read,rest⟩ := bind_read ok
  dsimp only [selectParts,LinkResolve.winners] at rest
  split at rest
  case h_2 => cases rest
  rename_i d entry
  obtain ⟨_,valid,next⟩ := bind_read rest
  obtain ⟨_,placed,extra⟩ := bind_read next
  obtain ⟨_,_,h⟩ := bind_read extra
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  have tests := (Bool.and_eq_true ..).mp (checked placed)
  refine ⟨⟨parts,read⟩,rfl,(valid_exact i).mp ((Bool.and_eq_true _ _).mp (checked valid)).1,entry,rfl,?_,?_,?_⟩
  · intro ps decoded
    rw [read] at decoded
    cases decoded
    exact ⟨rfl,rfl⟩
  · intro id mem
    simpa only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true,or_assoc]
      using List.all_eq_true.mp ((Bool.and_eq_true ..).mp tests.1).2 id mem
  intro p mem id assoc
  have pass := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
    (List.all_eq_true.mp tests.2 p mem)).1).1
  simpa only [assoc,Option.all_some,List.contains_iff_mem] using pass

end LinkObjects
