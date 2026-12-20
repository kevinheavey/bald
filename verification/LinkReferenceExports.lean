import LinkReferenceLocal

/-! Existence of a global output row for every live, resolved name.
A same-spelled local never participates in the global lookup. -/
namespace LinkReference
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Request} {j : Job} {out : ByteArray} {a : Site} {k : Nat} {d : Defn}

theorem assignment (ok : prepare r = .ok j) : j.setting = r.setting := by
  obtain ⟨_,_,input⟩ := prepared_inputs ok
  obtain ⟨⟨i,ps,abs⟩,_,rest⟩ := bind_read input
  obtain ⟨_,_,next⟩ := bind_read rest
  split at next <;> try contradiction
  obtain ⟨_,_,h⟩ := bind_read next
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  rfl

theorem winner_label (ok : prepare r = .ok j) (file : Executable j out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (ext : external k) (win : lookup j.source.input k = some d) :
    ∃ s ∈ labels j, key s.name = k ∧ s.decoded.binding ≠ 0 ∧ s.decoded.kind ≤ 2 ∧
      s.value = target (layout j) d ∧ s.size = d.size := by
  have model := implements file (supported ok)
  obtain ⟨id,origin⟩ := winner_origin ok win
  rcases origin with ⟨v,setting,rfl⟩ | ⟨ms,archive,idx,b,f,i,sym,pos,read,raw,row,
      _,yes,bounds,span,rfl⟩
  · have assign := (assignment ok).trans setting
    have zero : 0 ∈ j.absoluteIds := by simp [Job.absoluteIds,assign]
    refine ⟨⟨settingName,16,shnAbs,v,0⟩,List.mem_append_right _ ?_,id,by change (16:Nat) / 16 ≠ 0; decide,by change (16:Nat) % 16 ≤ 2; decide,?_,rfl⟩
    · simp [assign]
    · change v = (atId (layout j) 0).address + v
      rw [model.1.2.1.1 _ zero,Nat.zero_add]
  have global : sym.binding ≠ 0 := by
    intro loc
    simp only [fromSymbol,loc,ite_true] at id
    rw [← id,local_key] at ext
    contradiction
  have ordinary := bounds.1.resolve_left global
  have name := ordinary.1.2
  simp only [fromSymbol,ite_eq_right global] at id
  rcases span with abs | ⟨sec,atSec,sectionRow,range⟩
  · obtain ⟨other,loaded,input⟩ := prepared_inputs ok
    rw [archive] at loaded
    cases loaded
    let c : Absolute := ⟨fromSymbol idx i sym,sym⟩
    have m : c ∈ j.absolute := (parse_constants input c).mpr
      ⟨⟨idx,b,f,i,pos,read,row,abs,by change sym.kind ≠ 4; have := ordinary.2; omega,rfl⟩,
        by change lookup j.source.input (fromSymbol idx i sym).key = _; rwa [(winner_origin ok win).1]⟩
    refine ⟨⟨sym.name,sym.info,shnAbs,sym.value,sym.size⟩,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c,m,?_⟩)),
      id,global,ordinary.2,(absolute_target ok model m).2.2.1.symm,rfl⟩
    simp [c,name]
  have lim := Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose raw.2.1
  have ordinarySec : sym.sect ≠ shnAbs := by unfold shnAbs; omega
  simp only [defines,beq_iff_eq,ite_eq_right ordinarySec,Bool.and_eq_true,bne_iff_ne] at yes
  obtain ⟨_,p,mem,src,part,_⟩ := section_target ok model live named archive pos read atSec
    (Nat.pos_of_ne_zero yes.1) range win
  rw [← (layout_exact j).1] at mem
  obtain ⟨t,slot,rfl⟩ := List.mem_map.mp mem
  obtain ⟨n,atSlot⟩ := List.mem_iff_getElem?.mp slot
  obtain ⟨_,_,parsed⟩ := src.2.2.2.2.2.2.2.1
  have label : sym ∈ t.part.labels := by
    rw [(part_labels raw parsed).2]
    exact List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨i,by simpa using row⟩,
      by simp [name,sectionRow.2.1]⟩
  refine ⟨⟨sym.name,sym.info,n+1,t.base.address+sym.value,sym.size⟩,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(n,t),List.mk_mem_indexed_iff_getElem?.mpr atSlot,List.mem_filterMap.mpr ⟨sym,label,?_⟩⟩)),
    id,global,ordinary.2,?_,rfl⟩
  · simp [labelMatches,id,win,part,fromSymbol]
  · change _ = (atId (layout j) (idx*65536+sym.sect)).address+sym.value
    rw [← part,address file.2.placed slot]

theorem winner_row (ok : prepare r = .ok j) (file : Executable j out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (ext : external k) (win : lookup j.source.input k = some d) :
    ∃ i sym, let t := outputTables j
      t.decoded.symbols[i]? = some sym ∧ t.firstGlobal ≤ i ∧ key sym.name = k ∧
      sym.binding ≠ 0 ∧ sym.kind ≤ 2 ∧ sym.value = target (layout j) d ∧ sym.size = d.size := by
  obtain ⟨s,m,name,global,kind,addr,size⟩ := winner_label ok file live named ext win
  have inTail := (output_labels j).mem_iff.mpr m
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
      sym.binding ≠ 0 ∧ sym.kind ≤ 2 ∧ (sym.sect = shnAbs ∨ sym.sect < 0xff00) ∧
      a.owner = p.block.id ∧ a.addend = signed64 (number b (pos+16) 8) ∧ key sym.name = k ∧
      t.decoded.symbols[i]? = some exported ∧ t.firstGlobal ≤ i ∧ sym.name = exported.name ∧
      exported.binding ≠ 0 ∧ exported.kind ≤ 2 ∧
      exported.value = target (layout j) d ∧ exported.size = d.size := by
  obtain ⟨ms,p,idx,b,f,sec,pos,archive,mem,src,real,sym,row,owner,_,_,nm,add,_⟩ :=
    site_origin ok live named
  obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have table := tables src.2.1
  have bounds := (declarations parsed).2.2.2.2 _ sym row
  have global : sym.binding ≠ 0 := by
    intro loc
    rw [named,ite_eq_left loc,Option.some.injEq] at nm
    rw [nm,local_key] at ext
    contradiction
  rw [named,ite_eq_right global,Option.some.injEq] at nm
  obtain ⟨i,exported,slot,first,keyed,binding,ty,addr,size⟩ := winner_row ok file live named ext win
  refine ⟨ms,p,idx,b,f,sec,pos,sym,i,exported,archive,mem,src,table,real,row,
    global,(bounds.1.resolve_left global).2,?_,owner,add,nm.symm,slot,first,?_,binding,ty,addr,size⟩
  · by_cases zero : sym.sect = 0
    · exact .inr (by rw [zero]; decide)
    have defn : defines f sym := by simp [defines,global,zero]
    rcases (bounds.2 defn).2.2 with abs | ⟨s,atSec,_⟩
    · exact .inl abs
    exact .inr (Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose table.2.1)
  · obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol row
    obtain ⟨_,_,_,_,_,_,_,_,small'⟩ := (tables (readback ok file)).symbol slot
    exact key_unique small small' (nm.symm.trans keyed.symm)

end LinkReference
