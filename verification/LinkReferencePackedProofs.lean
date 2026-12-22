import LinkReferenceOutput

/-! The section index carried by a packed contribution identifies a
real ELF row. This connects the symbol publisher to the load proof
without requiring section, contribution and segment counts to agree. -/
namespace LinkReference
open LinkObjects LinkPlan Packing Relr.Elf.Objects

variable {j : Job} {r : Request} {b : ByteArray}

theorem allocated_row {i : Nat} {s : OutputSection} (m : (outputs j)[i]? = some s) :
    (outputTables j).headers[i+1]? = some (OutputTables.allocatedHeader (linkedRow (outputs j) 0 s)) := by
  have lt := (List.getElem?_eq_some_iff.mp m).choose
  have inside : i < (outputTables j).allocated.length := by
    simp only [outputTables,allocatedRows,List.length_append,List.length_map]
    omega
  rw [OutputTables.headers,List.getElem?_append_left (by simp [inside])]
  simp only [List.getElem?_cons_succ,List.getElem?_map]
  change Option.map _ ((allocatedRows j)[i]?) = _
  rw [allocatedRows,List.getElem?_append_left (by simpa using lt),List.getElem?_map,m]
  rfl

/-- The output section has the right type, flags, alignment and extent.
For initialized bytes the section-relative file offset equals the
section-relative address. BSS shares its load's file end. -/
theorem packed_section (ok : prepare r = .ok j) (image : Executable j b)
    {s : Slot} (m : s ∈ slots j) :
    let i := s.index + 1
    let h := OutputTables.allocatedHeader (linkedRow (outputs j) 0 s.output)
    let base := atId (layout j) s.part.block.id
    readHeader b (outputTables j).decoded i = .ok (h.name,h.sectionAt i,h.addr,h.alignment) ∧
    h.kind = (if s.part.note then 7 else if s.part.zeroFill then 8 else LinkArrays.code s.output.row.array) ∧
    h.flags = s.part.flags &&& outputMask ∧
    max 1 s.part.alignment ≤ h.alignment ∧ h.addr % h.alignment = 0 ∧
    h.addr ≤ base.address ∧ base.address + s.part.size ≤ h.addr + h.size ∧
    base.file = coordinate s.part (if s.part.zeroFill then h.start else h.start + (base.address - h.addr)) := by
  intro i h base
  obtain ⟨pos,_⟩ := slot_section m
  obtain ⟨_,sec⟩ := output_mem (List.mem_of_getElem? pos)
  obtain ⟨flags,zero,_⟩ := Group.attributes (slot_member m)
  obtain ⟨lo,hi,_⟩ := slot_bounds m
  unfold base
  rw [address image.2.placed m]
  refine ⟨read_header ok image (allocated_row pos),?_,flags,Group.alignment (slot_member m),
    (begins sec).2,lo,?_,?_⟩
  · simp only [h,OutputTables.allocatedHeader,linkedRow,OutputSection.row,zero,Group.note_eq (slot_member m)]
  · change s.piece.stop ≤ s.output.placed.addr + (s.output.placed.stop-s.output.placed.addr)
    rw [Placed.stop,Nat.add_sub_of_le (advances ..)]
    exact hi
  · apply congrArg (coordinate s.part)
    have bound := (Region.spans sec).1
    simp only [h,OutputTables.allocatedHeader,linkedRow,OutputSection.row,OutputSection.file,Slot.base,Slot.file,
      OutputSection.offset,zero]
    split
    · rfl
    · omega

theorem script_placement (ok : prepare r = .ok j) (image : Executable j b)
    {i : Nat} {g : Group} {a : Nat}
    (row : (design j).groups[i]? = some g) (requested : g.requested = some a) :
    ∃ h : SectionHeader,
      readHeader b (outputTables j).decoded (i+1) = .ok (g.name,h.sectionAt (i+1),a,g.align) ∧
      h.size = finish a g.parts g.padding - a := by
  rw [← output_groups,List.getElem?_map,Option.map_eq_some_iff] at row
  obtain ⟨s,pos,rfl⟩ := row
  have addr := (supported ok).2.1.2.2.2.1 s (List.mem_of_getElem? pos) a requested
  refine ⟨OutputTables.allocatedHeader (linkedRow (outputs j) 0 s),?_,?_⟩
  · rw [read_header ok image (allocated_row pos),← addr]
    rfl
  · rw [← addr]
    rfl

end LinkReference
