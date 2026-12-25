import SharedSections
import BaldJoinInputs
import LinkReferenceWinners

/-! Which inputs the reference leaves out. It reads each section of a selected file with contents and permissions that matter,
and without `--gc-sections` it keeps those whose group won. -/
open LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Relr.Elf.Objects (readInfoAs nameAt sectionNames)
open LinkReference.Equivalence (Contents Contribution Contributes)
namespace BaldStage
variable {σ : Type} [bald_output_apply_types.Foreign σ] {x : Settings} {d : Demand} {raw : List ByteArray} {m : Match}
  {opt : LinkOptions} {i : Input} {ps : List Part}

private theorem catalogue_facts {idx b mode f md} (ok : catalogue idx b mode f = .ok md) :
    f.sections[sectionNames b]? = some md.strings ∧ md.object.fileSlot = some idx := by
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  rename_i strings found
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  exact ⟨found,rfl⟩

private theorem metadata_facts {idx b mode f md} (ok : metadata idx b mode f = .ok md) :
    f.sections[sectionNames b]? = some md.strings ∧ md.object.fileSlot = some idx := by
  unfold metadata at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  simp only [Bool.false_eq_true,ite_false] at ok
  obtain ⟨n,table,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  exact catalogue_facts table

/-- The reader makes a part of such a section. -/
private theorem part_made {idx b mode f md s r} (known : Targets.Static mode) (ok : readPart idx b mode f md s = .ok r)
    (loads : s.flags &&& 2 ≠ 0) (grants : s.flags &&& 5 ≠ 0) (keep : s.flags &&& 0x80000000 = 0) (live : s.size ≠ 0) :
    ∃ p e, r = some (p,e) ∧ p.block.id = s.index + LinkIndex.stride * idx ∧ p.block.object = md.object ∧
      p.block.unwind = isUnwind p.name ∧ p.flags = s.flags ∧
      nameAt b md.strings (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4) = .ok p.name ∧ (Relr.Elf.number b 18 2 = 62 → startup p.name p.flags = true → p.block.retain = true) := by
  have note : (s.flags == 2) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at grants; exact grants rfl
  unfold readPart partFrom at ok
  have some_ : (s.flags &&& 2 == 0 || (mode != .certificate && (excluded s || (s.kind == 7 && s.flags == 2 && specialNote b f s))) ||
      (s.size == 0 && !((mode == .reference || mode == .pic || mode == .picRuntime) && emptyAnchor b md.strings f s))) = false := by
    simp [excluded,loads,keep,live,note]
  rw [ite_eq_right (by rw [some_]; simp)] at ok
  obtain ⟨spelt,named,next⟩ := bind_read ok
  have no : (isUnwind spelt && mode == .certificate) = false := by rcases known with rfl | rfl <;> cases isUnwind spelt <;> rfl
  rw [ite_eq_right (by rw [no]; simp)] at next
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨_,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst h
  refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,named,fun machine yes => ?_⟩
  have m : (mode != .certificate) = true := by rcases known with rfl | rfl <;> rfl
  simp only at yes ⊢
  simp [m,machine,yes]

private theorem machine_read {b f} (ok : readInfoAs 8 1 b = .ok f) : Relr.Elf.number b 18 2 = 62 := by
  by_contra no
  have other : (Relr.Elf.number b 18 2 == 62) = false := by simpa using no
  unfold readInfoAs Relr.Elf.Objects.readInfoFor at ok
  simp only [show ((8:Nat) == 4) = false from rfl,Bool.false_eq_true,ite_false,other,Bool.and_false,Bool.false_and] at ok
  cases ok

/-- **The selected program has such a section**, unless its group lost or `--gc-sections` drops it. -/
theorem Decoded.has (decoded : Decoded d opt i ps) (plain : opt.script = none) {files : List ByteArray} (contents : Contents d files)
    {k : Nat} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {s : Relr.Elf.Objects.Section}
    (selected : some k ∈ (select i).map Object.fileSlot) (at_ : files[k]? = some b) (read : readInfoAs 8 1 b = .ok f)
    (here : s ∈ f.sections.toList)
    (loads : s.flags &&& 2 ≠ 0) (grants : s.flags &&& 5 ≠ 0) (keep : s.flags &&& 0x80000000 = 0) (live : s.size ≠ 0)
    {st : Relr.Elf.Objects.Section} (strings : f.sections[sectionNames b]? = some st) {n : List Nat}
    (called : nameAt b st (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4) = .ok n) {gc : Bool} {start : Defn} :
    ∃ p ∈ ps, p.block.id = s.index + LinkIndex.stride * k ∧ p.block.unwind = isUnwind n ∧
      (s.index + LinkIndex.stride * k ∉ discarded i → gc = false ∨ startup n s.flags = true → p ∈ alive gc opt i ps start) := by
  obtain ⟨ms,a,members,dec⟩ := decoded.read
  obtain ⟨ms',members',rfl⟩ := contents
  cases members.symm.trans members'
  obtain ⟨units,loaded,more⟩ := bind_read dec
  obtain ⟨liv,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,eq,_⟩ := assembled
  subst eq
  have take : liv k = true := active k (input ▸ selected)
  have file : (k,b) ∈ (d.request.regular ++ ms).indexed := by
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
    exact List.mem_iff_getElem.mpr ⟨k,by simpa using lt,by rw [List.getElem_indexed,e]⟩
  obtain ⟨u,um,one⟩ := read_all mapped _ file
  obtain ⟨_,_,_,_,_,_,full,_⟩ := input_facts one
  have ok := full take
  obtain ⟨⟨unit,sizes⟩,readu,rest⟩ := bind_read ok
  obtain ⟨_,single,h⟩ := bind_read rest
  change Except.ok (ε := String) unit = _ at h
  cases h
  obtain ⟨f',whole,rest⟩ := bind_read readu
  cases read.symm.trans whole
  obtain ⟨md,table,rest⟩ := bind_read rest
  obtain ⟨rows,mapped',h⟩ := bind_read rest
  have same : (d.reading == .picRuntime) = false := by rcases reading_static d with h | h <;> rw [h] <;> rfl
  simp only [same,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨r,mr,made⟩ := read_all mapped' s here
  obtain ⟨p,e,rfl,number_,object,unwind,flags,named,retain⟩ := part_made (reading_static d) made loads grants keep live
  obtain rfl : n = p.name := by
    rw [(metadata_facts table).1] at strings
    cases strings
    rw [called] at named
    cases named
    rfl
  rw [← flags]
  have mu : p ∈ (rows.filterMap id).map Prod.fst := List.mem_map.mpr ⟨(p,e),List.mem_filterMap.mpr ⟨_,mr,rfl⟩,rfl⟩
  have inside : Part.realign (opt.subRules (unitInput d.request.regular.length opt d.reading units)) p ∈
      (units.flatMap UnitFile.parts).map (Part.realign (opt.subRules (unitInput d.request.regular.length opt d.reading units))) ++
        (allocations (unmasked (unitInput d.request.regular.length opt d.reading units))).map (commonPart opt) :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,um,mu⟩))
  refine ⟨_,inside,number_,unwind,fun won why => ?_⟩
  -- The file is selected, and so is the object that its sections name.
  have chosen : p.block.object ∈ select i := by
    obtain ⟨o,mo,slot⟩ := List.mem_map.mp selected
    have there := input_member ((select_exact i _).mp rfl) mo
    rw [← input] at there
    have there : o = opt.command ∨ o ∈ units.map UnitFile.object := by
      have : o ∈ opt.extra d.reading ++ units.map UnitFile.object := by
        simpa [unitInput] using there
      rcases reading_static d with h | h <;> rw [h] at this <;> simpa [LinkOptions.extra] using this
    rcases there with rfl | there
    · cases slot
    · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp there
      obtain ⟨⟨k',b'⟩,file',one'⟩ := (read_map mapped v).mp mv
      obtain ⟨_,md',_,cat,obj,_,_,_⟩ := input_facts one'
      have slot' : k' = k := by rw [obj,(catalogue_facts cat).2] at slot; simpa using slot
      subst slot'
      have same : b' = b := by
        have one := List.mem_iff_getElem.mp file; have two := List.mem_iff_getElem.mp file'
        obtain ⟨n,ln,en⟩ := one; obtain ⟨n',ln',en'⟩ := two
        rw [List.getElem_indexed] at en en'
        cases en; cases en'; rfl
      subst same
      rw [one] at one'
      cases one'
      change p.block.object ∈ _
      rw [object]
      exact mo
  have belongs_ (qs : List Part) : belongs (Broken.rooted gc opt i qs start) (Part.realign (opt.subRules (unitInput d.request.regular.length opt d.reading units)) p).block = true :=
    decide_eq_true ⟨chosen,by rw [show (Part.realign (opt.subRules (unitInput d.request.regular.length opt d.reading units)) p).block.id = _ from number_]; exact won,
      by simp [Broken.rooted,LinkOptions.excluded,plain]⟩
  unfold alive keptBy
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inside,belongs_ _⟩,?_⟩
  rcases why with rfl | start_
  · simp [reachable,Broken.rooted]
  · -- The reference always keeps these.
    have kept := retain (machine_read read) start_
    simp only [Function.comp_apply,reachable,Bool.or_eq_true]
    right
    rw [List.contains_iff_mem,live_exact]
    refine .root ?_
    simp only [Broken.rooted,List.mem_append]
    refine .inr (.inl ?_)
    unfold retainedRoots
    refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_map_of_mem inside,?_⟩,kept⟩,rfl⟩
    exact belongs_ _

/-- The part has the name, the flags and the size that the reference reads for a section of a selected file. -/
def SectionIn (files : List ByteArray) (i : Input) (p : Part) : Prop :=
  ∃ k b f s st, some k ∈ (select i).map Object.fileSlot ∧ files[k]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ s ∈ f.sections.toList ∧
    f.sections[sectionNames b]? = some st ∧ p.block.id = s.index + LinkIndex.stride * k ∧
    nameAt b st (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4) = .ok p.name ∧
    s.flags = p.flags ∧ s.size = p.size ∧ (s.kind == 8) = p.zeroFill

theorem SectionIn.described {files : List ByteArray} {i : Input} {p : Part} (h : SectionIn files i p) (loads : p.flags &&& 2 = 2) :
    ∃ x, Contributes files i x ∧ SectionOf x p := by
  obtain ⟨k,b,f,s,st,selected,at_,read,here,strings,_,called,flags,size,zero⟩ := h
  exact ⟨⟨s,p.name,Relr.Elf.number b (Relr.Elf.number b 40 8 + 64*s.index + 48) 8⟩,
    ⟨k,b,f,st,selected,at_,read,Array.mem_toList_iff.mp here,by dsimp only; rw [flags,loads]; decide,strings,by rw [Nat.mul_comm 64]; exact called,rfl⟩,
    rfl,flags,size,zero⟩

theorem Offers.script {own : List Nat → Prop} (offers : Offers d own opt) (plain : d.request.options.script = none) : opt.script = none := by
  cases offers with
  | plain => exact plain
  | chosen _ _ => exact plain
  | supplied h => obtain ⟨_,_,rfl,_⟩ := h; exact plain

/-- **The reference leaves out only an empty input, one without permissions that matter, or one that `--gc-sections` drops.**
Bald drops a section whose group lost, a section with SHF_EXCLUDE and unwind records before it bins the others. -/
theorem Understood.left {s : Stages σ} {files args xs p} (u : Understood s files args d xs raw m p) {t : Target} (chosen : Selects d t)
    {held : List ByteArray} (contents : Contents d held) {q : Part} (shows_ : SectionIn held t.job.source.input q) (loads : q.flags &&& 2 = 2)
    (keep : q.flags &&& 0x80000000 = 0) (code : isUnwind q.name = false)
    (won : ∃ file sec v, p.files[file]? = some v ∧ sec < v.file.sections.val.length ∧ q.block.id = m.section file sec ∧ p.binding.dropped file sec = false)
    (own : ∀ r ∈ t.job.parts ++ t.tls, r.block.id = q.block.id → q = r) (out : q ∉ t.job.parts ++ t.tls) :
    q.size = 0 ∨ q.flags &&& 5 = 0 ∨ d.request.gc = true ∧ startup q.name q.flags = false := by
  obtain ⟨_,opt,i,ps,start,offers,decoded,input,_,_,parts⟩ := chosen.world (own := p.binding.Own) (script u.asks) u.owns
  obtain ⟨_,bound⟩ := u.bound opt i ps offers decoded
  rw [input] at shows_
  obtain ⟨k,b,f,s,st,selected,at_,read,here,strings,number_,called,flags,size,_⟩ := shows_
  by_cases empty : q.size = 0
  · exact .inl empty
  by_cases grants : q.flags &&& 5 = 0
  · exact .inr (.inl grants)
  obtain ⟨r,mr,id_,unwind,alive_⟩ := decoded.has (offers.script (script u.asks)) contents selected at_ read here
    (by rw [flags,loads]; decide) (by rw [flags]; exact grants) (by rw [flags]; exact keep) (by rw [size]; exact empty) strings called
    (gc := d.request.gc) (start := start)
  have same : r.block.id = q.block.id := id_.trans number_.symm
  have wins : s.index + LinkIndex.stride * k ∉ discarded i := fun lost => by
    obtain ⟨file,sec,v,there,inside,at',kept⟩ := won
    have := (bound.groups file sec v there inside ⟨r,mr,same.trans at'⟩).1 (by rw [← at',number_]; exact lost)
    rw [kept] at this
    cases this
  have never : ¬(d.request.gc = false ∨ startup q.name s.flags = true) := fun why => by
    have there := (parts r).mpr ⟨alive_ wins why,by rw [unwind]; exact code⟩
    exact out (own r there same ▸ there)
  rw [not_or] at never
  exact .inr (.inr ⟨by simpa using never.1,by rw [← flags]; simpa using never.2⟩)

#print axioms Understood.left
#print axioms Decoded.has
end BaldStage
