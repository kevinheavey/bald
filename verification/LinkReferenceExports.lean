import LinkReferenceLocal

/-! Existence of a global output row for every live, resolved name.
A same-spelled local never participates in the global lookup. -/
namespace LinkReference
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Request} {j : Job} {out : ByteArray} {a : Site} {k : Nat} {d : Defn}

theorem options_eq (ok : prepare r = .ok j) : j.options = r.options := by
  obtain ⟨_,_,input⟩ := prepared_inputs ok
  exact (parsed_plan input).options

theorem assignment_base {v : Assignment} (h : v ∈ j.options.definitions) : 0 ∈ j.absoluteIds := by
  rw [Job.absoluteIds,List.mem_eraseDups]
  apply List.mem_append_left
  have nonempty := List.ne_nil_of_mem h
  simp [Job.assignmentIds,nonempty]

theorem common_part (ok : prepare r = .ok j) {l} (model : Implements j l out)
    {c : Common} (live : c ∈ allocations (unmasked j.source.input)) (retained : Retained j c.defn.sectionId) :
    commonPart j.options c ∈ j.parts := by
  rcases retained with zero | ⟨p,m,id⟩ | ⟨a,m,id⟩
  · simp [Common.defn,inputCommon] at zero
  · obtain ⟨_,_,_,_,parts⟩ := prepared ok
    rcases parts p m with ⟨x,alloc,rfl⟩ | ⟨_,_,_,_,src⟩
    · rw [← common_unique ok alloc live id]
      exact m
    have range := ordinary_slot src
    simp only [id,Common.defn,inputCommon] at range
    rw [(LinkIndex.split (by decide)).2] at range
    contradiction
  · obtain ⟨⟨_,_,_,_,_,_,_,_,_,abs,_,eq⟩,_⟩ := absolute_target ok model m
    rw [eq] at id
    simp only [fromSymbol,abs,inputAbs,Common.defn,inputCommon] at id
    have bad := (LinkIndex.unique (by decide) (by decide)).mp id
    exact False.elim (by have := bad.2; contradiction)

theorem winner_label (ok : prepare r = .ok j) (file : Executable j out)
    (retained : Retained j d.sectionId) (ext : external k) (win : lookup j.source.input k = some d) :
    ∃ s ∈ labels j, key s.name = k ∧ s.decoded.binding ≠ 0 ∧ s.decoded.kind ≤ 2 ∧
      s.value = target (layout j) d ∧ s.size = d.size := by
  have model := implements file (supported ok)
  obtain ⟨id,origin⟩ := winner_origin ok win
  rcases origin with ⟨v,assigned,rfl⟩ | ⟨ms,archive,idx,b,f,i,sym,pos,read,raw,row,
      _,yes,bounds,span,rfl⟩ | ⟨c,live,rfl⟩
  · have assign : v ∈ j.options.definitions := by rwa [options_eq ok]
    have zero := assignment_base assign
    refine ⟨assignedLabel j v,List.mem_append_right _ (List.mem_map_of_mem assign),id,
      by change (16:Nat) / 16 ≠ 0; decide,by change (16:Nat) % 16 ≤ 2; decide,?_,rfl⟩
    change v.value = (atId (layout j) 0).address + v.value
    rw [model.1.2.1.1 _ zero,Nat.zero_add]
  case inr.inr =>
    have name := (common_name ok live).1
    change c.key = k at id
    have mem := common_part ok model live retained
    obtain ⟨t,slot,same⟩ := slot_for mem
    let sym : Objects.Symbol := ⟨c.name,inputCommon,17,0,0,c.size⟩
    have label : sym ∈ t.part.labels := by rw [same]; exact List.mem_singleton_self _
    refine ⟨LinkReference.label j c.name 17 (t.index+1) (t.base.address+0) c.size,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨t,slot,List.mem_filterMap.mpr ⟨sym,label,?_⟩⟩)),
      name.trans id,by change (17:Nat) / 16 ≠ 0; decide,by change (17:Nat) % 16 ≤ 2; decide,?_,rfl⟩
    · have test : labelMatchesBy (winners j.forLabels.source.input).find t.part sym := by
        unfold labelMatchesBy winners
        rw [j.forLabels_exact.2.1]
        rw [same]
        simp [sym,Objects.Symbol.binding,Objects.Symbol.kind,name,id,win,commonPart,Common.defn]
      simp only [test,ite_true]
      rfl
    · have placed := address file.2.placed slot
      rw [same] at placed
      change t.base.address+0 = (atId (layout j) (commonPart j.options c).block.id).address + 0
      rw [placed]
  have global : sym.binding ≠ 0 := by
    intro loc
    simp only [fromSymbol,loc,ite_true] at id
    rw [← id,local_key] at ext
    contradiction
  have ordinary := bounds.1.resolve_left global
  have regular := regular_section raw (sym := sym) span
  have kind := ordinary.2.ordinary regular
  have name := ordinary.1.2
  simp only [fromSymbol,ite_eq_right global] at id
  rcases span with abs | ⟨sec,atSec,sectionRow,range⟩
  · obtain ⟨other,loaded,input⟩ := prepared_inputs ok
    rw [archive] at loaded
    cases loaded
    let c : Absolute := ⟨fromSymbol idx i sym,sym⟩
    have m : c ∈ j.absolute := (parse_constants input c).mpr
      ⟨⟨idx,b,f,i,pos,read,row,abs,by change sym.kind ≠ 4; omega,rfl⟩,
        by change lookup j.source.input (fromSymbol idx i sym).key = _; rwa [(winner_origin ok win).1]⟩
    refine ⟨label j sym.name sym.info inputAbs sym.value sym.size,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c,m,?_⟩)),
      id,global,kind,(absolute_target ok model m).2.2.1.symm,rfl⟩
    simp [c,name]
  have lim := Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose raw.2.1
  have ordinarySec : sym.sect ≠ inputAbs := by unfold inputAbs; omega
  simp only [defines,beq_iff_eq,ite_eq_right ordinarySec,Bool.and_eq_true,bne_iff_ne] at yes
  obtain ⟨_,p,mem,src,part,_⟩ := section_target ok model archive pos read atSec
    (Nat.pos_of_ne_zero yes.1) range retained
  obtain ⟨t,slot,rfl⟩ := slot_for mem
  obtain ⟨_,_,cs,q,parsed,eq⟩ := src.2.2.2.2.2.2.2.1
  have label : sym ∈ t.part.labels := by
    rw [eq, show (Part.realign cs q).labels = q.labels from rfl,(part_labels raw parsed).2]
    exact List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨i,by simpa using row⟩,
      by simp [name,sectionRow.2.1]⟩
  refine ⟨LinkReference.label j sym.name sym.info (t.index+1) (t.base.address+sym.value) sym.size,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨t,slot,List.mem_filterMap.mpr ⟨sym,label,?_⟩⟩)),
    id,global,kind,?_,rfl⟩
  · simp [winners,labelMatchesBy,j.forLabels_exact.2.1,id,win,part,fromSymbol,regular]
    rfl
  · change t.base.address + sym.value = (atId (layout j) (sym.sect + LinkIndex.stride * idx)).address+sym.value
    rw [← part,address file.2.placed slot]

theorem winner_row (ok : prepare r = .ok j) (file : Executable j out)
    (retained : Retained j d.sectionId) (ext : external k) (win : lookup j.source.input k = some d) :
    ∃ i sym, let t := outputTables j
      t.decoded.symbols[i]? = some sym ∧ t.firstGlobal ≤ i ∧ key sym.name = k ∧
      sym.binding ≠ 0 ∧ sym.kind ≤ 2 ∧ sym.value = target (layout j) d ∧ sym.size = d.size := by
  obtain ⟨s,m,name,global,kind,addr,size⟩ := winner_label ok file retained ext win
  have inTail := (output_labels j).mpr m
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_tail inTail)
  have raw := (directory_correct ok file).2.2.2.2.1 i _ atRow
  refine ⟨i,s.decoded,raw.1,?_,name,global,kind,addr,size⟩
  exact Nat.le_of_not_gt (fun h => global ((global_boundary atRow).mp h))

/-- The use and definition need not come from the same input object.
They do use the same bytes for the name, including non-UTF8 names. -/
theorem external_origin (ok : prepare r = .ok j) (file : Executable j out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (ext : external k) (win : lookup j.source.input k = some d) :
    ∃ ms p idx b f sec pos sym i exported, let t := outputTables j
      r.members = .ok ms ∧ p ∈ j.parts ∧ Origin (r.regular ++ ms) p idx b f sec ∧
      Tables b f ∧ Rela b f sec pos ∧ f.symbols[number b (pos+12) 4]? = some sym ∧
      sym.binding ≠ 0 ∧ AllowedType sym 2 ∧ (sym.sect = inputAbs ∨ isCommon sym.sect ∨ sym.sect < 0x100000000) ∧
      a.owner = p.block.id ∧ a.addend = signed64 (number b (pos+16) 8) ∧ key sym.name = k ∧
      t.decoded.symbols[i]? = some exported ∧ t.firstGlobal ≤ i ∧ sym.name = exported.name ∧
      exported.binding ≠ 0 ∧ exported.kind ≤ 2 ∧
      exported.value = target (layout j) d ∧ exported.size = d.size := by
  obtain ⟨ms,p,idx,b,f,sec,pos,archive,mem,src,real,sym,row,owner,_,_,nm,add,_⟩ :=
    site_origin ok live named
  obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have table := tables src.2.1
  have bounds := (declarations parsed).bounds _ sym row
  have global : sym.binding ≠ 0 := by
    intro loc
    rw [named,ite_eq_left loc,Option.some.injEq] at nm
    rw [nm,local_key] at ext
    contradiction
  rw [named,ite_eq_right global,Option.some.injEq] at nm
  obtain ⟨i,exported,slot,first,keyed,binding,ty,addr,size⟩ := winner_row ok file (retains_target ok live named win) ext win
  refine ⟨ms,p,idx,b,f,sec,pos,sym,i,exported,archive,mem,src,table,real,row,
    global,(bounds.1.resolve_left global).2,?_,owner,add,nm.symm,slot,first,?_,binding,ty,addr,size⟩
  · by_cases zero : sym.sect = 0
    · exact .inr (.inr (by rw [zero]; decide))
    have defn : defines f sym := by simp [defines,global,zero]
    rcases (bounds.2 defn).2.2 with abs | ⟨s,atSec,_⟩ | ⟨tag,_⟩
    · exact .inl abs
    · exact .inr (.inr (Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose table.2.1))
    exact .inr (.inl tag)
  · obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol row
    obtain ⟨_,_,_,_,_,_,_,_,small'⟩ := (tables (readback ok file)).symbol slot
    exact key_unique small small' (nm.symm.trans keyed.symm)

end LinkReference
