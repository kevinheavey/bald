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
    (file : (pieDirectory j entry dyn size).RuntimeHeader b) :
    loads b = piePrograms j dyn size := by
  let t := pieOutputTables j
  exact read_resident_programs_as (kind := 3) (machine := 62) (flags := 0) (osabi := t.osabi)
    (entryPoint := entry) (off := t.shoff) (count := t.count) fun c m =>
      file c (List.mem_append_left _ m)

private theorem header_size (j : Job) (dyn : LinkPlan.Base) (size : Nat) :
    64 + 56 * (piePrograms j dyn size).length = noteStart j + 56 := by
  cases h : j.options.riscvAttributes.isEmpty <;> cases prop : j.propertyBytes.isEmpty <;>
    simp [piePrograms,pieProperty,attributePrograms,h,prop,noteStart,phCount,
      Job.extraHeaders,Job.propertyCount,region_count,section_note_count] <;> omega

def Placed (j : Job) (relax pack : Bool) (plan : Plan) (fs : Manifest) (b : ByteArray) :=
  ∃ shape, placement j relax pack = .ok shape ∧
    let out := extend j relax shape
    let l := layout out
    manifest j l (LinkPlan.atId l (freshId j)) relax pack = .ok fs ∧
    fields j l (LinkPlan.atId l (freshId j)) relax ⊆ plan.fields ∧
    plan.userEntry = LinkPlan.target l j.start ∧
    Aligned j l (loads b) ∧ PieScript.Replayed j.options.script out l (64 + 56*(loads b).length) ∧
    DynamicMapped (loads b)

/-- Read both the alignment and the header dimensions used to replay
the original SECTIONS expressions from the emitted program headers. -/
theorem pie_header_layout {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest} {b : ByteArray}
    (ok : piePlan j relax pack = .ok (plan,fs)) (file : plan.dir.RuntimeHeader b) :
    Placed j relax pack plan fs b := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨shape,sizes,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,spec,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,aligned,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  refine ⟨shape,sizes,spec,fun _ m => List.mem_append_left _ (List.mem_append_left _ m),rfl,?_⟩
  rw [programs_written file,header_size]
  exact of_decide_eq_true (checked aligned)

theorem pie_aligned {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest} {b : ByteArray}
    (ok : piePlan j relax pack = .ok (plan,fs)) (file : plan.ValidFile b) :
    Placed j relax pack plan fs b :=
  pie_header_layout ok file.1.runtimeHeader

/-- Use the same layout for the emitted fields, script expressions and
rebasing guarantee, including a retry without relaxation. -/
theorem link_placement {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j relax plan fs, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      prepare opts r = .ok ⟨plan,some fs⟩ ∧ plan.ValidFile b ∧
      Placed j relax opts.pack plan fs b := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  obtain ⟨j,relax,inputs,mode,made⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,p,done⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst x
  obtain ⟨file,_⟩ := link_loaded ready ok
  exact ⟨j,relax,plan,fs,inputs,mode,ready,file,pie_aligned p file⟩

/-- Both program headers refer to the same file and physical bytes,
including when a script gives .dynamic a separate load address. -/
theorem link_dynamic {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ d ∈ loads b, ∃ p ∈ loads b, DynamicLoad d p := by
  obtain ⟨_,_,_,_,_,_,_,_,placed⟩ := link_placement ok pie
  obtain ⟨_,_,_,_,_,_,_,mapped⟩ := placed
  exact mapped

theorem property_written {j : Job} {entry dyn size} {b : ByteArray}
    (file : (pieDirectory j entry dyn size).Present b)
    (nonempty : j.propertyBytes.isEmpty = false) : PropertyMapped j.propertyBytes b := by
  let pos := noteStart j + 56
  have ph := programs_written file.runtimeHeader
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

private theorem planned {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ out e d n, plan.dir = pieDirectory out e d n ∧ out.source = j.source ∧
      j.parts ⊆ out.parts ∧ TableLayout out := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨shape,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,tables,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  have base : (withGot j relax).source = j.source ∧ j.parts ⊆ (withGot j relax).parts := by
    unfold withGot
    dsimp only
    split
    · exact ⟨rfl,List.Subset.refl _⟩
    · exact ⟨rfl,fun _ m => List.mem_cons_of_mem _ m⟩
  exact ⟨extend j relax shape,_,_,_,rfl,base.1,
    fun _ m => List.mem_append_left _ (List.mem_append_left _ (base.2 m)),
    of_decide_eq_true (Bool.and_eq_true_iff.mp (checked tables)).2⟩

theorem linked_directory {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j out e d n, input r = .ok j ∧ out.source = j.source ∧
      j.parts ⊆ out.parts ∧ TableLayout out ∧ (pieDirectory out e d n).Present b := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  have verified := link_correct ok
  simp only [check,ready,Bool.and_eq_true] at verified
  have valid := ((check_iff ..).mp verified.1).1
  obtain ⟨j,relax,inputs,_,made⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,p,done⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst x
  obtain ⟨out,entry,dyn,n,dir,source,parts,tables⟩ := planned p
  change plan.dir.Present b at valid
  rw [dir] at valid
  exact ⟨j,out,entry,dyn,n,inputs,source,parts,tables,valid⟩

theorem link_property {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j, input r = .ok j ∧ (j.propertyBytes.isEmpty = false → PropertyMapped j.propertyBytes b) := by
  obtain ⟨j,out,_,_,_,inputs,source,_,_,valid⟩ := linked_directory ok pie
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
  obtain ⟨j,out,_,_,_,inputs,_,parts,tables,valid⟩ := linked_directory ok pie
  refine ⟨j,out,_,_,_,inputs,valid,?_⟩
  intro p m note
  have plain := tables.2.1 p (parts m) note
  obtain ⟨s,mem,rfl⟩ := slot_for (parts m)
  have sectionMem := List.mem_of_getElem? (slot_section mem).1
  have view : noteProgram s.output ∈ sectionNotes out := by
    simp only [sectionNotes,plain,Option.isSome_none,Bool.false_eq_true,ite_false,notePrograms]
    exact List.mem_map_of_mem (List.mem_filter.mpr
      ⟨sectionMem,(Packing.Group.note_eq (slot_member mem)).trans note⟩)
  have load : s.output.region.program ∈ (regions out).map Packing.Region.program :=
    List.mem_map_of_mem (output_mem sectionMem).1
  rw [programs_written valid.runtimeHeader]
  simp only [piePrograms,List.mem_append]
  exact ⟨s,mem,rfl,.inl (.inr (.inl (.inr view))),.inl (.inl (.inl (.inr load)))⟩

end LinkReference.Pic
