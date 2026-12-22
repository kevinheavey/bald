import LinkPicImageProofs
import LinkReferencePool

/-! A static PIE needs one more program header than a fixed link.
Read the ordinary note segments and both views of the selected GNU
properties from the completed file. -/
namespace LinkReference.Pic
open LinkLayout LinkObjects Relr.Elf Relr.Mapping

def PropertyMapped (data : List Nat) (b : ByteArray) :=
  let pos := 64 + 56 * (loads b).length
  let n := data.length
  ∃ h ∈ loads b, h.segment.kind = 1 ∧ h.segment.offset = 0 ∧
  Program.linear ⟨4,pos,h.segment.vaddr+pos,n,n⟩ 4 8 ∈ loads b ∧
  Program.linear ⟨0x6474e553,pos,h.segment.vaddr+pos,n,n⟩ 4 8 ∈ loads b ∧
  ∀ i x, data[i]? = some x → bytes b (pos+i) = x

private theorem programs_written {j : Job} {entry dyn size} {b : ByteArray}
    (file : (pieDirectory j entry dyn size).Present b) :
    loads b = piePrograms j dyn size := by
  let t := pieOutputTables j
  exact read_programs_as (kind := 3) (machine := 62) (flags := 0) (osabi := t.osabi)
    (entryPoint := entry) (off := t.shoff) (count := t.count) fun c m =>
      file.2 c (List.mem_append_left _ (List.mem_append_left _ m))

private theorem header_size (j : Job) (dyn : LinkPlan.Base) (size : Nat) :
    64 + 56 * (piePrograms j dyn size).length = noteStart j + 56 := by
  cases h : j.options.riscvAttributes.isEmpty <;> cases prop : j.propertyBytes.isEmpty <;>
    simp [piePrograms,pieProperty,attributePrograms,h,prop,noteStart,phCount,
      Job.extraHeaders,Job.propertyCount,region_count,section_note_count] <;> omega

theorem pie_aligned {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest} {b : ByteArray}
    (ok : piePlan j relax pack = .ok (plan,fs)) (file : plan.ValidFile b) :
    ∃ l, manifest j l (LinkPlan.atId l (freshId j)) relax pack = .ok fs ∧
      fields j l (LinkPlan.atId l (freshId j)) relax ⊆ plan.fields ∧
      Aligned j l (loads b) := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,spec,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,aligned,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  refine ⟨_,spec,fun _ m => List.mem_append_left _ (List.mem_append_left _ m),?_⟩
  rw [programs_written file.1]
  exact of_decide_eq_true (checked aligned)

/-- The rebasing guarantee is for the same layout as the emitted fields,
including a retry without relaxation. Read the alignment from the file. -/
theorem link_placement {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j l relax plan fs, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      prepare opts r = .ok ⟨plan,some fs⟩ ∧ plan.ValidFile b ∧
      manifest j l (LinkPlan.atId l (freshId j)) relax opts.pack = .ok fs ∧
      fields j l (LinkPlan.atId l (freshId j)) relax ⊆ plan.fields ∧ Aligned j l (loads b) := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  obtain ⟨j,relax,inputs,mode,made⟩ := prepared ready
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,p,done⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst x
  obtain ⟨file,_⟩ := link_loaded ready ok
  obtain ⟨l,spec,included,aligned⟩ := pie_aligned p file
  exact ⟨j,l,relax,plan,fs,inputs,mode,ready,file,spec,included,aligned⟩

theorem property_written {j : Job} {entry dyn size} {b : ByteArray}
    (file : (pieDirectory j entry dyn size).Present b)
    (nonempty : j.propertyBytes.isEmpty = false) : PropertyMapped j.propertyBytes b := by
  let pos := noteStart j + 56
  have ph := programs_written file
  have off : 64 + 56 * (loads b).length = pos := by
    rw [ph,header_size]
  unfold PropertyMapped
  rw [off,ph]
  refine ⟨Program.linear ⟨1,0,pieBase j,beginAt j,beginAt j⟩ 4 (pieAlignment j),
    ?_,rfl,rfl,?_,?_,?_⟩
  · simp [piePrograms]
  · simp [piePrograms,pieProperty,nonempty,pos]
  · simp [piePrograms,pieProperty,nonempty,pos]
  exact fun _ _ atByte => literal_read (Present.append (Present.append file.2).1).2 atByte

def LookupParts (j : Job) :=
  [".dynamic",".dynstr",".dynsym",".hash"].map LinkReserved.ascii ⊆ j.parts.map Part.name

private theorem planned {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ out e d n, plan.dir = pieDirectory out e d n ∧ out.source = j.source ∧
      out.options = j.options ∧ j.parts ⊆ out.parts ∧ LookupParts out := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  have base : (withGot j relax).source = j.source ∧ (withGot j relax).options = j.options ∧
      j.parts ⊆ (withGot j relax).parts := by
    unfold withGot
    dsimp only
    split
    · exact ⟨rfl,rfl,List.Subset.refl _⟩
    · exact ⟨rfl,rfl,fun _ m => List.mem_cons_of_mem _ m⟩
  refine ⟨_,_,_,_,rfl,base.1,base.2.1,
    fun _ m => List.mem_append_left _ (List.mem_append_left _ (base.2.2 m)),?_⟩
  unfold LookupParts
  rw [List.map_append]
  exact fun _ m => List.mem_append_right _ m

private theorem input_options {r : Request} {j : Job} (ok : input r = .ok j) :
    j.options = r.options := by
  obtain ⟨_,_,parsed,_⟩ := inspected_inputs ok
  obtain ⟨⟨_,_,_⟩,_,rest⟩ := bind_read parsed
  dsimp only [selectParts,LinkResolve.winners] at rest
  split at rest <;> try contradiction
  obtain ⟨_,_,rest⟩ := bind_read rest
  obtain ⟨_,_,rest⟩ := bind_read rest
  obtain ⟨_,_,last⟩ := bind_read rest
  cases last
  rfl

theorem linked_directory {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j out e d n, input r = .ok j ∧ out.source = j.source ∧ out.options.script = none ∧
      j.parts ⊆ out.parts ∧ LookupParts out ∧ (pieDirectory out e d n).Present b := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  have verified := link_correct ok
  simp only [check,ready,Bool.and_eq_true] at verified
  have valid := ((check_iff ..).mp verified.1).1
  obtain ⟨j,relax,inputs,_,made⟩ := prepared ready
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,p,done⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst x
  obtain ⟨out,entry,dyn,n,dir,source,options,parts,lookup⟩ := planned p
  change plan.dir.Present b at valid
  rw [dir] at valid
  refine ⟨j,out,entry,dyn,n,inputs,source,?_,parts,lookup,valid⟩
  rw [options,input_options inputs]
  obtain ⟨_,scripts,_⟩ := bind_read ready
  simpa [pie] using checked scripts

theorem link_property {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j, input r = .ok j ∧ (j.propertyBytes.isEmpty = false → PropertyMapped j.propertyBytes b) := by
  obtain ⟨j,out,_,_,_,inputs,source,_,_,_,valid⟩ := linked_directory ok pie
  refine ⟨j,inputs,?_⟩
  have same : out.propertyBytes = j.propertyBytes :=
    congrArg (fun s : LinkPlan.Source => LinkProperty.encode (LinkProperty.merged s.input)) source
  rw [← same]
  exact property_written valid

/-- Every retained ordinary note has both its PT_NOTE view and its
owning PT_LOAD in the PIE program table, even when inputs coalesce. -/
theorem link_notes {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j out e d n, input r = .ok j ∧ (pieDirectory out e d n).Present b ∧
      ∀ p ∈ j.parts, p.note = true →
        ∃ s ∈ slots out, s.part = p ∧ noteProgram s.output ∈ loads b ∧
          s.output.region.program ∈ loads b := by
  obtain ⟨j,out,_,_,_,inputs,_,plain,parts,_,valid⟩ := linked_directory ok pie
  refine ⟨j,out,_,_,_,inputs,valid,?_⟩
  intro p m note
  obtain ⟨s,mem,rfl⟩ := slot_for (parts m)
  have sectionMem := List.mem_of_getElem? (slot_section mem).1
  have view : noteProgram s.output ∈ sectionNotes out := by
    simp only [sectionNotes,plain,Option.isSome_none,Bool.false_eq_true,ite_false,notePrograms]
    exact List.mem_map_of_mem (List.mem_filter.mpr
      ⟨sectionMem,(Packing.Group.note_eq (slot_member mem)).trans note⟩)
  have load : s.output.region.program ∈ (regions out).map Packing.Region.program :=
    List.mem_map_of_mem (output_mem sectionMem).1
  rw [programs_written valid]
  simp only [piePrograms,List.mem_append]
  exact ⟨s,mem,rfl,.inl (.inr (.inl (.inr view))),.inl (.inl (.inl (.inr load)))⟩

end LinkReference.Pic
