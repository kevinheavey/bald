import LinkReferenceRuntimeImage
import LinkReferenceScriptAudit
import LinkReferenceSpec

/-! The packed LOAD and PT_TLS entries in the emitted ELF refer to the
same pieces. The script sees the actual number of program headers. -/
namespace LinkReference.Runtime.Scripted
open LinkObjects LinkPlan Relr.Elf Packing Relr.Dynamic Relr.Dynamic.TlsLayout

variable {j : Job} {src : String} {x : Image} {p : Plan j.parts} {s : Slot} {b : ByteArray}
variable {frames : ScriptFrames.Data} {rs : List Frames.Record}
set_option maxRecDepth 4096

theorem accepted (ok : place j src rs = .ok x) :
    ∃ p, ScriptLayout.plan src j (ScriptLayout.auxiliary j.parts) = some p ∧
      Valid j p ∧ ∃ data, ScriptFrames.render (outputs j p) (layout j p) rs = .ok data ∧
        image j p data = x := by
  unfold place at ok
  split at ok <;> try contradiction
  rename_i p planned
  obtain ⟨_,check,ok⟩ := bind_read ok
  obtain ⟨data,rendered,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  exact ⟨p,planned,of_decide_eq_true (checked check),data,rendered,rfl⟩

theorem headers (encoded : (image j p frames).encode = some b) :
    loads b = programs j p := by
  apply read_programs (osabi := (tables j p).osabi) (entryPoint := target (layout j p) j.start)
    (off := (tables j p).shoff) (count := (tables j p).count)
    (machine := 62) (flags := 0)
  exact fun c m => (Image.correct encoded).1.2 c (List.mem_append_left _ (List.mem_append_left _ m))

theorem actual_size (ok : Valid j p) (encoded : (image j p frames).encode = some b) :
    ScriptLayout.tableSize b = size j p := by
  have read {c : Cell} (m : c ∈ elfHeader (tables j p).osabi (target (layout j p) j.start) (programs j p).length
      (tables j p).shoff ((tables j p).count)) : number b c.pos c.width = c.val :=
    (Image.correct encoded).1.2 c (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
  have eh : number b 52 2 = 64 := read (c := ⟨52,2,64⟩) (by simp [elfHeader])
  have ent : number b 54 2 = 56 := read (c := ⟨54,2,56⟩) (by simp [elfHeader])
  have ph : number b 56 2 = (programs j p).length :=
    read (c := ⟨56,2,(programs j p).length⟩) (by simp [elfHeader])
  have rs : (regions j p).length = (runs p.groups).length := by
    simpa only [regions,List.length_map] using
      congrArg List.length (inventory (origin+body j p) (disk j p) (runs p.groups))
  have ts : (template j p).toList.length = (j.parts.any fun x => isTls x.flags).toNat := by
    rw [← ok.2.1]
    unfold template
    cases header (outputs j p) <;> rfl
  have fs : (ScriptFrames.index (outputs j p)).toList.length =
      (j.parts.any ScriptLayout.frameIndex).toNat := by
    rw [← ok.2.2.2.1]
    cases ScriptFrames.index (outputs j p) <;> rfl
  rw [ScriptLayout.tableSize,eh,ent,ph,size,ScriptLayout.headerSize,ScriptLayout.auxiliary]
  have props : (propertyPrograms j.propertyBytes (size j p)).length = j.propertyCount := by
    cases h : j.propertyBytes.isEmpty <;> simp [propertyPrograms,Job.propertyCount,h]
  simp only [programs,List.length_append,List.length_map,rs,ts,fs,props,List.length_cons,List.length_nil]
  omega

private theorem base (encoded : (image j p frames).encode = some b) (mem : s ∈ slots j p) :
    atId (layout j p) s.part.block.id = s.base := by
  have placed := (Image.correct encoded).2.placed
  exact lookup_base (b := s.base) (of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1)
    (List.mem_append_left _ (List.mem_map_of_mem mem))

theorem positions (ready : place j src rs = .ok x) (source : j.options.script = some src)
    (encoded : x.encode = some b) : ScriptAt j x.placement (ScriptLayout.tableSize b) := by
  obtain ⟨p,selected,ok,data,_,rfl⟩ := accepted ready
  simp only [ScriptLayout.plan,Script.bind_ok] at selected
  obtain ⟨_,_,cs,parsed,_,valid,_,run,_,arrays,eq⟩ := selected
  cases eq
  have result : ScriptLayout.replay src j (ScriptLayout.tableSize b) = some p := by
    rw [actual_size ok encoded]
    simp [ScriptLayout.replay,parsed,size,ScriptLayout.solved run,Script.guard_ok valid,Script.guard_ok arrays,guard]
  simp only [ScriptAt,source,Option.mem_some_iff,forall_eq',result,Option.isSome_some,true_and]
  intro g mem a req x inside
  have groups : (outputs j p).map (fun t => t.placed.group) = p.groups := allocated_groups ..
  rw [← groups] at mem
  obtain ⟨t,row,rfl⟩ := List.mem_map.mp mem
  have start := Option.some.inj ((ok.2.2.1 t row).1.symm.trans req)
  rw [← start] at inside
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem row
  have atRow : (i,(outputs j p)[i]) ∈ (outputs j p).indexed :=
    List.mk_mem_indexed_iff_getElem?.mpr (List.getElem?_eq_getElem h)
  have slot : (⟨i,(outputs j p)[i],x⟩ : Slot) ∈ slots j p :=
    List.mem_flatMap.mpr ⟨_,atRow,List.mem_map_of_mem inside⟩
  exact congrArg Base.address (base encoded slot)

private theorem member (mem : s ∈ slots j p) :
    s.output ∈ outputs j p ∧ s.piece ∈ s.output.placed.pieces ∧
    s.part ∈ s.output.placed.group.parts := by
  obtain ⟨⟨i,t⟩,atRow,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp inside
  refine ⟨List.mem_of_getElem? (List.mk_mem_indexed_iff_getElem?.mp atRow),h,?_⟩
  rw [← preserved t.placed.addr t.placed.group.parts t.placed.group.padding]
  exact List.mem_map_of_mem h

/-- LOAD permissions, address, alignment and file extent apply also to
ordinary contributions sharing a region with the TLS template. -/
theorem resident (ok : Valid j p) (encoded : (image j p frames).encode = some b) (mem : s ∈ slots j p) :
    ∃ h ∈ loads b, Houses s.part (atId (layout j p) s.part.block.id) h := by
  obtain ⟨row,inside,part⟩ := member mem
  have loc : s.output.region ∈ regions j p ∧ s.output.placed ∈ s.output.region.sections := by
    obtain ⟨r,m,out⟩ := List.mem_flatMap.mp row
    obtain ⟨_,h,eq⟩ := List.mem_map.mp out
    rw [← eq]
    exact ⟨m,h⟩
  let r := s.output.region
  rw [headers encoded,base encoded mem]
  refine ⟨r.program,List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem loc.1))))),?_⟩
  obtain ⟨lo,hi,span⟩ := Region.spans loc.2
  obtain ⟨a,z,align⟩ := aligned inside
  obtain ⟨_,same,perm⟩ := Group.attributes part
  obtain ⟨_,left,right⟩ := r.extents
  refine ⟨rfl,(Region.permissions loc.2).trans perm,Nat.le_trans lo a,?_,align⟩
  rw [same] at span
  simp only [Packing.Region.program,Region.load,Nat.add_sub_of_le left,Nat.add_sub_of_le (Nat.le_trans left right)]
  cases h : s.part.zeroFill <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at span ⊢
  · exact ⟨Nat.le_trans z span,by simp [Slot.file,OutputSection.offset,h,Slot.base,r]⟩
  · have safe : r.program.SafeTail := ok.1.2 r loc.1
    refine ⟨Nat.le_trans span a,Nat.le_trans z hi,safe.zeroAt ?_ ?_⟩ <;>
      simp only [Packing.Region.program,Region.load,Nat.add_sub_of_le left,Nat.add_sub_of_le (Nat.le_trans left right)]
    · exact Nat.le_trans span a
    · exact Nat.le_trans z hi

/-- At every byte of a selected TLS input the module offsets from
PT_TLS either point at the same file byte as the LOAD, or are beyond
the template's file image in its zero-initialized suffix. -/
theorem template_bytes (ok : Valid j p) (encoded : (image j p frames).encode = some b)
    (mem : s ∈ slots j p) (tls : isTls s.part.flags) (i : Nat) (inside : i < s.part.size) :
    ∃ h, template j p = some h ∧ tlsProgram h ∈ loads b ∧
      h.vaddr % h.align = h.offset % h.align ∧
      let a := atId (layout j p) s.part.block.id
      let k := a.address + i - h.vaddr
      h.vaddr + k = a.address + i ∧ k < h.memsz ∧
      (if s.part.zeroFill then h.filesz ≤ k else k < h.filesz ∧ h.offset + k = a.file + i) := by
  obtain ⟨row,position,part⟩ := member mem
  have attr := (ok.2.2.1 _ row).2 _ part
  have m : s.part ∈ j.parts := by
    apply p.perm.mem_iff.mp
    have groups : (outputs j p).map (fun t => t.placed.group) = p.groups := allocated_groups ..
    rw [← groups]
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem row,part⟩
  obtain ⟨h,head⟩ := Option.isSome_iff_exists.mp (ok.2.1.trans (List.any_eq_true.mpr ⟨_,m,tls⟩))
  obtain ⟨_,_,align,all⟩ := ok.2.2.2.2 h head
  rw [headers encoded,base encoded mem]
  refine ⟨h,head,by simp [programs,template,head],align,?_⟩
  have span := all _ row
  have nz : s.piece.part.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) inside)
  rw [Fits,← attr,ite_eq_left tls] at span
  obtain ⟨lo,hi,_,extent⟩ := span
  obtain ⟨a,z,_⟩ := aligned position
  have first : s.output.region.addr ≤ s.output.placed.addr := by
    obtain ⟨r,_,out⟩ := List.mem_flatMap.mp row
    obtain ⟨_,h,eq⟩ := List.mem_map.mp out
    rw [← eq]
    exact (Region.spans h).1
  rw [(Group.attributes part).2.1] at extent
  simp only [Slot.part] at extent inside ⊢
  by_cases eq : s.piece.part.zeroFill = true <;>
    simp only [Slot.base,coordinate,ite_eq_right nz,eq,Bool.false_eq_true,ite_true,ite_false,Slot.file,OutputSection.file,
      OutputSection.offset,(Group.attributes part).2.1,Piece.stop,Slot.part,Placed.stop] at extent hi z ⊢ <;>
    omega

end LinkReference.Runtime.Scripted
