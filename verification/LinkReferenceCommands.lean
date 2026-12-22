import LinkReferencePublished

/-! The entry and each required name are strong demands during archive
extraction and roots during section GC. The output contains each name
and the ELF header names an address inside an executable input section. -/
namespace LinkReference
open LinkResolve LinkObjects LinkLayout LinkPlan Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Request} {j : Job} {out : ByteArray}

theorem command_root (ok : prepare r = .ok j) {n : SymbolName}
    (req : n ∈ r.options.start :: r.options.forced) :
    ⟨key n.bytes,false⟩ ∈ (select j.source.input).flatMap Object.required ∧
    ∃ d, lookup j.source.input (key n.bytes) = some d ∧ d.sectionId ∈ j.source.roots ∧
      Retained j d.sectionId := by
  obtain ⟨_,_,_,left,_⟩ := input_declarations ok
  obtain ⟨_,_,parse⟩ := prepared_inputs ok
  have plan := parsed_plan parse
  obtain ⟨rest,selected⟩ := regular_prefix ((select_exact j.source.input _).mp rfl)
  have member : ⟨key n.bytes,false⟩ ∈ (select j.source.input).flatMap Object.required := by
    rw [selected,left]
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)),
      List.mem_map_of_mem req⟩
  refine ⟨member,?_⟩
  cases win : lookup j.source.input (key n.bytes) with
  | none => exact False.elim (plan.sound.2 _ member rfl ((lookup_missing ..).mp win))
  | some d =>
    have root : d.sectionId ∈ j.source.roots := by
      obtain ⟨_,decoded⟩ := plan.inputs
      have roots := (plan.roots decoded).1
      rw [roots,LinkOptions.roots]
      apply List.mem_append_left
      rcases List.mem_cons.mp req with rfl | forced
      · rw [plan.entry] at win
        cases win
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨n,forced,by simp [win]⟩))
    refine ⟨d,rfl,root,?_⟩
    rcases plan.placed _ root with zero | kept | constant
    · exact .inl zero
    · have parts := (parse_origin parse).1
      rw [← lookup_oracle] at parts
      rw [← parts,List.map_map] at kept
      exact .inr (.inl (List.mem_map.mp kept))
    · exact .inr (.inr constant)

theorem command_row (ok : prepare r = .ok j) (file : Executable j out) {n : SymbolName}
    (req : n ∈ r.options.start :: r.options.forced) :
    ∃ d i sym, let t := outputTables j
      lookup j.source.input (key n.bytes) = some d ∧ t.decoded.symbols[i]? = some sym ∧
      t.firstGlobal ≤ i ∧ sym.name = n.bytes ∧ sym.value = target (layout j) d ∧
      sym.size = d.size ∧ sym.binding ≠ 0 ∧ sym.sect ≠ 0 := by
  obtain ⟨_,d,win,_,kept⟩ := command_root ok req
  obtain ⟨i,sym,row,first,keyed,global,_,addr,size⟩ :=
    winner_row ok file kept (external_key n.small n.named) win
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := (tables (readback ok file)).symbol row
  obtain ⟨_,_,_,_,_,_,defn,_⟩ := published_global ok file row first
  exact ⟨d,i,sym,win,row,first,key_unique small n.small keyed,addr,size,global,defn⟩

private theorem entry_section (ok : prepare r = .ok j) :
    0 < j.start.sectionId % LinkIndex.stride ∧ j.start.sectionId % LinkIndex.stride < 0x100000000 := by
  obtain ⟨p,m,id,_,init,_⟩ := (supported ok).2.2.1
  obtain ⟨_,_,_,_,parts⟩ := prepared ok
  rcases parts p m with ⟨_,_,rfl⟩ | ⟨idx,b,f,s,_,raw,atSec,slot,_,_,kind,_⟩
  · contradiction
  simp only [init,Bool.false_eq_true,ite_false,LinkArrays.initialized] at kind
  have positive := (input_extent raw atSec (by omega)).1
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp atSec
  rw [Array.getElem?_toList] at pos
  have eq := ((tables raw).2.2.1 _ _ pos).2.1
  have limit := Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).choose (tables raw).2.1
  unfold LinkIndex.stride at *
  omega

/-- Read the selected entry's name and offset from its physical file.
The placement may be the reference layout or an audited external one. -/
theorem entry_origin (ok : prepare r = .ok j) {l : Layout} (file : Implements j l out) :
    lookup j.source.input (key r.options.start.bytes) = some j.start ∧
    ∃ (ms : List ByteArray) (idx : Nat) (b : ByteArray) (f : FileInfo) (i : Nat)
      (sym : Objects.Symbol) (p : Part) (sec : Section), r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ f.symbols[i]? = some sym ∧
      sym.name = r.options.start.bytes ∧ sym.binding ≠ 0 ∧ sym.sect = sec.index ∧
      sym.value < p.size ∧ partPermissions p = 5 ∧ p.zeroFill = false ∧
      number out 24 8 = (atId l p.block.id).address + sym.value := by
  obtain ⟨_,_,parse⟩ := prepared_inputs ok
  have win := (parsed_plan parse).entry
  refine ⟨win,?_⟩
  have range := entry_section ok
  obtain ⟨id,source⟩ := winner_origin ok win
  rcases source with ⟨v,_,eq⟩ | ⟨ms,archive,idx,b,f,i,sym,pos,read,raw,row,_,yes,bounds,span,eq⟩ |
      ⟨c,_,eq⟩
  · simp [eq,Assignment.defn] at range
  case inr.inr =>
    simp only [eq,Common.defn,inputCommon] at range
    unfold LinkIndex.stride at *
    omega
  have global : sym.binding ≠ 0 := by
    intro loc
    simp [eq,fromSymbol,loc] at id
    exact separate_names r.options.start.small idx i id.symm
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := raw.symbol row
  have keyEq : key sym.name = key r.options.start.bytes := by simpa [eq,fromSymbol,global] using id
  rcases span with abs | ⟨sec,atSec,header,within⟩
  · simp only [eq,fromSymbol,abs,inputAbs] at range
    unfold LinkIndex.stride at *
    omega
  have positive : sym.sect > 0 := by
    simp only [eq,fromSymbol] at range
    unfold LinkIndex.stride at *
    omega
  obtain ⟨entryPart,mem,part,exec,init,limit⟩ := (supported ok).2.2.1
  have kept : Retained j (sym.sect + LinkIndex.stride * idx) := .inr (.inl ⟨entryPart,mem,by rw [part,eq];rfl⟩)
  obtain ⟨_,p,m,origin,block,_⟩ := section_target ok file archive pos read atSec positive within kept
  have same : p.block.id = j.start.sectionId := by rw [block,eq];rfl
  have identical := part_unique ok m mem (same.trans part.symm)
  subst entryPart
  refine ⟨ms,idx,b,f,i,sym,p,sec,archive,m,origin,row,key_unique small r.options.start.small keyEq,
    global,header.2.1.symm,?_,exec,init,?_⟩
  · rw [eq] at limit
    exact limit
  · rw [file.1.1.2.2.2.2.1,target,same,eq]
    rfl

end LinkReference
