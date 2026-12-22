import LinkReferenceScriptAudit

/-! Check each script fill through a file-backed load at its virtual
address. Alternate layouts need neither canonical offsets nor sections. -/
namespace LinkReference.ScriptFill
open LinkObjects Packing Relr.Dynamic.Script Relr.Elf

def Reads (b : ByteArray) (flags : Nat) (x : Fill.Span) (h : Program) : Prop :=
  h.segment.kind = 1 ∧ h.flags = flags ∧ h.segment.vaddr ≤ x.addr ∧
  x.addr+x.size ≤ h.segment.vaddr+h.segment.filesz ∧
  ∀ i ∈ List.range x.size, bytes b (h.segment.offset+(x.addr-h.segment.vaddr)+i) = Fill.byte x.pattern i

instance (b flags x h) : Decidable (Reads b flags x h) := by unfold Reads; infer_instance

def Matches (j : Job) (ps : List Program) (b : ByteArray) : Prop :=
  ∀ src ∈ j.options.script, ∀ p ∈ ScriptLayout.replay src j (ScriptLayout.tableSize b),
    ∀ g ∈ p.groups, ∀ x ∈ g.fills, ∃ h ∈ ps, Reads b g.perm x h

instance (j ps b) : Decidable (Matches j ps b) := by unfold Matches; infer_instance

theorem from_cells {j : Job} {b : ByteArray}
    (size : ScriptLayout.headerSize ((runs (design j).groups).length + j.extraHeaders + noteCount j) =
      ScriptLayout.tableSize b)
    (fit : ScriptFit j)
    (present : ∀ c ∈ data (outputs j), Relr.Elf.number b c.pos c.width = c.val) :
    Matches j (programs j) b := by
  intro src source p replay
  rw [ScriptLayout.replayed_size size fit source] at replay
  cases replay
  intro g mem x gap
  rw [← output_groups] at mem
  obtain ⟨o,row,rfl⟩ := List.mem_map.mp mem
  obtain ⟨reg,part⟩ := output_mem row
  have inside := fit.2.2.1 o row x gap
  obtain ⟨disk,start,stop⟩ := inside
  obtain ⟨lo,_,endPos⟩ := Region.spans part
  rw [ite_eq_right (Bool.eq_false_iff.mp disk)] at endPos
  refine ⟨o.region.program,List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem reg))),
    rfl,Region.permissions part,Nat.le_trans lo start,?_,?_⟩
  · change x.addr+x.size ≤ o.region.addr + (o.region.backed-o.region.addr)
    rw [Nat.add_sub_of_le o.region.extents.2.1]
    exact Nat.le_trans stop endPos
  intro i lt
  have cell := present _ (written row gap ⟨disk,start,stop⟩ (List.mem_range.mp lt))
  have eq : o.file + (x.addr-o.placed.addr) = o.region.file + (x.addr-o.region.addr) := by
    rw [OutputSection.file,OutputSection.offset,ite_eq_right (Bool.eq_false_iff.mp disk)]
    omega
  simp only [Relr.Elf.number,Relr.Store.read,eq] at cell
  exact cell

theorem encoded {j : Job} {b : ByteArray} {machine flags : Nat}
    (image : Executable j b machine flags) (fit : ScriptFit j) :
    Matches j (programs j) b :=
  from_cells (ScriptLayout.read_header_size image) fit fun c m =>
    image.1.read_fill c (member.mpr (Or.inr m))

end LinkReference.ScriptFill
