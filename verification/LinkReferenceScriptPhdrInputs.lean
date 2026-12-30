import LinkReferenceScriptPhdrProofs
import LinkReferencePackedStorage
import LinkReferenceIndexWords

/-! Follow a selected contribution through the indexed section list
and the inherited PHDRS tags to the same load that contains its bytes. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects Relr.Dynamic
open Packing (OutputSection Group)

set_option maxRecDepth 4096
variable {s : Spec} {j : Job} {z : Slot} {b : ByteArray} {machine flags : Nat}

theorem placed_exact (s : Spec) (j : Job) :
    ((placed s j).map Slot.part).Perm j.parts := by
  rw [placed,member_parts,output_order]
  exact (Packing.design j).perm

def output (s : Spec) (o : OutputSection) :=
  span s o.placed.group o.placed.addr o.file o.placed.stop

structure Within (p : Part) (base : Base) (x : Span) : Prop where
  permissions : x.perm = partPermissions p
  kind : x.output.nobits = p.zeroFill
  minimum : max 1 p.alignment ≤ x.output.align
  outputAligned : x.output.pos.v % x.output.align = 0
  aligned : base.address % max 1 p.alignment = 0
  lo : x.output.pos.v ≤ base.address
  hi : base.address + p.size ≤ x.output.pos.v + x.output.size
  file : p.zeroFill = false →
    base.file = coordinate p (x.output.pos.f + (base.address-x.output.pos.v))

theorem within_output (mem : z ∈ placed s j) :
    output s z.output ∈ packed s j ∧ Within z.part z.base (output s z.output) := by
  obtain ⟨row,piece⟩ := member_section mem
  have live := List.mem_of_getElem? row
  have sec := (region_section live).2
  have member : z.part ∈ z.output.placed.group.parts := by
    rw [← Packing.preserved z.output.placed.addr z.output.placed.group.parts z.output.placed.group.padding]
    exact List.mem_map_of_mem piece
  obtain ⟨_,zero,flags⟩ := Group.attributes member
  obtain ⟨lo,hi,aligned⟩ := Packing.aligned piece
  refine ⟨List.mem_map_of_mem (f := output s) live,flags,zero,Group.alignment member,
    (Packing.begins sec).2,aligned,lo,?_,?_⟩
  · change z.piece.stop ≤ z.output.placed.addr + (z.output.placed.stop-z.output.placed.addr)
    rw [Packing.Placed.stop,Nat.add_sub_of_le (Packing.advances ..)]
    exact hi
  · intro backed
    apply congrArg (coordinate z.part)
    change z.file = z.output.file + (z.piece.addr-z.output.placed.addr)
    have first := (Packing.Region.spans sec).1
    simp only [Slot.file,OutputSection.file,OutputSection.offset,zero,backed,Bool.false_eq_true,ite_false]
    omega

theorem Within.houses {p : Part} {base : Base} {x : Span} {h : Region.Header}
    (member : Within p base x) (cover : Covers h x) : Houses p base (program h) := by
  obtain ⟨kind,flags,_,lo,hi,_,file⟩ := cover
  have prog : program h = ⟨⟨1,h.f,h.v,h.bytes,h.mem⟩,h.flags,h.align,h.p⟩ := by
    simp [program,kind,stackKind]
  rw [prog]
  refine ⟨rfl,flags.trans member.permissions,Nat.le_trans lo member.lo,?_,member.aligned⟩
  rw [member.kind] at file
  split
  · rename_i zero
    rw [ite_eq_left zero] at file
    refine ⟨Nat.le_trans file.1 member.lo,Nat.le_trans member.hi hi,?_⟩
    have safe := file.2
    rw [prog] at safe
    have left := member.lo
    have right := member.hi
    unfold Program.ZeroAt at safe ⊢
    omega
  · rename_i backed
    rw [ite_eq_right backed] at file
    refine ⟨Nat.le_trans member.hi file.1,?_⟩
    rw [member.file (Bool.eq_false_iff.mpr backed),file.2]
    apply congrArg (coordinate p)
    have lower := member.lo
    dsimp only
    omega

private theorem recorded (ok : check s j machine flags b) :
    (image s j (table s (packed s j)) machine flags).dir.Present b ∧
    ∀ o ∈ rows s j, o.placed.group.requested = some o.placed.addr := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i im done
  obtain ⟨_,rfl⟩ := prepared done
  have disk := of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).1
  refine ⟨disk,?_⟩
  unfold prepare at done
  obtain ⟨_,_,done⟩ := bind_read done
  obtain ⟨_,pos,_⟩ := bind_read done
  intro o mem
  exact eq_of_beq (List.all_eq_true.mp ((Bool.and_eq_true ..).mp (checked pos)).2 o mem)

def SectionRead (s : Spec) (j : Job) (b : ByteArray) (z : Slot) : Prop :=
  let i := z.index + 1
  let pos := number b 40 8 + i * number b 58 2
  let h := OutputTables.allocatedHeader (declaredRow (rows s j) z.output)
  i < sectionCount b ∧ readSection b 8 i pos = h.sectionAt i ∧
    number b (pos+16) 8 = z.output.placed.addr ∧ number b (pos+48) 8 = z.output.placed.group.align ∧
    h.flags = z.part.flags &&& outputMask ∧
    h.kind = (if z.part.note || z.output.placed.group.first.name == Packing.ScriptWords.propertyName then 7 else if z.part.zeroFill then 8 else LinkArrays.code z.output.row.array)

theorem input_section (ok : check s j machine flags b) (mem : z ∈ placed s j) :
    z.output.placed.group.requested = some z.output.placed.addr ∧ SectionRead s j b z := by
  obtain ⟨disk,position⟩ := recorded ok
  obtain ⟨row,piece⟩ := member_section mem
  have member : z.part ∈ z.output.placed.group.parts := by
    rw [← Packing.preserved z.output.placed.addr z.output.placed.group.parts z.output.placed.group.padding]
    exact List.mem_map_of_mem piece
  obtain ⟨attr,zero,_⟩ := Group.attributes member
  let t := tables s j
  let ps := table s (packed s j)
  have cell {c : Cell} (h : c ∈ elfHeader t.osabi (target (placement s j) j.start)
      ps.length t.shoff t.count 2 machine flags) :=
    disk.2 c (List.mem_append_left _ (List.mem_append_left _ h))
  have off : number b 40 8 = t.shoff := cell (c := ⟨40,8,t.shoff⟩) (by simp [elfHeader])
  have stride : number b 58 2 = 64 := cell (c := ⟨58,2,64⟩) (by simp [elfHeader])
  have raw : number b 60 2 = countField t.count :=
    cell (c := ⟨60,2,countField t.count⟩) (by simp [elfHeader])
  have limit := (List.getElem?_eq_some_iff.mp row).choose
  have lt : z.index < t.allocated.length := by
    simp only [t,tables,List.length_append,List.length_map]
    omega
  have slot : t.headers[z.index+1]? =
      some (OutputTables.allocatedHeader (declaredRow (rows s j) z.output)) := by
    rw [OutputTables.headers,List.getElem?_append_left (by simp [lt])]
    simp only [List.getElem?_cons_succ,List.getElem?_map]
    change Option.map _ ((rows s j).map (declaredRow (rows s j)) ++ _)[z.index]? = _
    rw [List.getElem?_append_left (by simpa using limit),List.getElem?_map,row]
    rfl
  have cells : Present b t.cells := disk.read_tail
  have count := OutputTables.section_count cells (by rfl) off raw
  obtain ⟨found,addr,alignment,_⟩ := OutputTables.row cells slot
  refine ⟨position _ (List.mem_of_getElem? row),?_⟩
  simp only [SectionRead,off,stride,count]
  refine ⟨by unfold OutputTables.count; omega,found,addr,alignment,attr,?_⟩
  simp only [OutputTables.allocatedHeader,declaredRow,noteOutput,Packing.linkedRow,OutputSection.row,zero,
    Packing.Group.note_eq member]

/-- A selected input has an actual section row and a named program slot.
The contribution's own relocation base, its parent section, and the
loader all agree, including for unbacked storage. -/
theorem packed_input (ok : check s j machine flags b) {p : Part} (part : p ∈ j.parts) :
    ∃ z ∈ placed s j, z.part = p ∧ (rows s j)[z.index]? = some z.output ∧
      z.output.placed.group.requested = some z.output.placed.addr ∧ SectionRead s j b z ∧
      atId (placement s j) p.block.id = z.base ∧ Within p z.base (output s z.output) ∧
      LoadedPart b p z.base ∧
      ∃ (i : Nat) (d : Region.Decl) (h : Region.Header) (tags : List String),
        s.decls[i]? = some d ∧ (loads b)[i]? = some (program h) ∧
        ((output s z.output).output,tags) ∈ Region.tagged [] ((packed s j).map Span.output) ∧
        d.name ∈ tags ∧ d.kind = 1 ∧ d.flags = partPermissions p ∧ Houses p z.base (program h) := by
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp ((placed_exact s j).mem_iff.mpr part)
  obtain ⟨position,read⟩ := input_section ok mem
  obtain ⟨live,inside⟩ := within_output mem
  obtain ⟨i,d,h,tags,decl,load,marked,name,kind,perms,cover⟩ := published ok live
  have house := inside.houses cover
  have file := (implements ok).1
  have storage := house.stored (List.mem_map_of_mem (List.mem_of_getElem? load)) (mapped file.1)
  have pos : atId (placement s j) z.part.block.id = z.base :=
    lookup_base (b := z.base) (of_decide_eq_true ((Bool.and_eq_true ..).mp file.2.placed).1)
      (List.mem_append_left _ (List.mem_map_of_mem mem))
  exact ⟨z,mem,rfl,(member_section mem).1,position,read,pos,inside,storage,
    i,d,h,tags,decl,load,marked,name,kind,perms.trans inside.permissions,house⟩

end LinkReference.ScriptPhdr
