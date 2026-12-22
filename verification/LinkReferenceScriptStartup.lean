import LinkReferenceScriptPhdrInputs

/-! Relate the file coordinates of every instruction in a startup
alignment gap to the program header chosen by an explicit script. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Elf Relr.Mapping Packing

variable {s : Spec} {j : Job} {x : Slot} {b : ByteArray} {machine flags : Nat}

def OutsideStartup (s : Spec) (j : Job) (a : Nat) :=
  ∀ x y, (x,y) ∈ (placed s j).zip (placed s j).tail → x.index = y.index →
    Startup.fallThrough x.piece y.piece → a < x.piece.stop ∨ y.piece.addr ≤ a

private theorem disk_address (mem : x ∈ placed s j) (disk : x.part.zeroFill = false) :
    x.output.placed.group.zero = false ∧ x.output.placed.addr ≤ x.piece.addr ∧
      x.piece.stop ≤ x.output.placed.stop ∧
      x.file = x.output.file + (x.piece.addr-x.output.placed.addr) := by
  obtain ⟨row,piece⟩ := member_section mem
  have first := (Region.spans (region_section (List.mem_of_getElem? row)).2).1
  have zero : x.output.placed.group.zero = false := (within_output mem).2.kind.trans disk
  obtain ⟨lo,hi,_⟩ := aligned piece
  refine ⟨zero,lo,hi,?_⟩
  simp only [Slot.file,OutputSection.file,OutputSection.offset,zero,disk,Bool.false_eq_true,ite_false]
  omega

theorem instruction_span {c : Cell} (cell : c ∈ Startup.padding (placed s j)) :
    c.width = 1 ∧ ∃ o ∈ rows s j, o.placed.group.zero = false ∧ o.file ≤ c.pos ∧
      c.pos - o.file < o.placed.stop - o.placed.addr ∧
      ¬ OutsideStartup s j (o.placed.addr + (c.pos-o.file)) := by
  obtain ⟨x,y,pair,same,code,lo,hi,width,_⟩ := Startup.padding_iff.mp cell
  obtain ⟨mx,my⟩ := List.of_mem_zip pair
  have my' := List.mem_of_mem_tail my
  have row := (member_section mx).1
  have other := (member_section my').1
  rw [← same,row] at other
  have eq := Option.some.inj other
  have init := code
  simp only [Startup.fallThrough,Bool.and_eq_true,Bool.not_eq_true'] at init
  obtain ⟨disk,left,_,xp⟩ := disk_address mx init.1.1.2
  obtain ⟨_,right,last,yp⟩ := disk_address my' init.1.2
  rw [← eq] at right last yp
  rw [Slot.fileStop,fileSize,Slot.part,ite_eq_right (Bool.eq_false_iff.mp init.1.1.2)] at lo
  unfold Piece.stop at last
  refine ⟨width,x.output,List.mem_of_getElem? row,disk,by omega,by omega,?_⟩
  intro absent
  have h := absent x y pair same code
  unfold Piece.stop at h
  omega

theorem outside_instructions (ok : check s j machine flags b)
    {a f : Nat} (hole : OutsideStartup s j a) (off : offsetOf (segments b) a = some f)
    {c : Cell} (cell : c ∈ Startup.padding (placed s j)) :
    c.stop ≤ f ∨ f < c.pos := by
  obtain ⟨width,o,m,disk,left,inside,active⟩ := instruction_span cell
  by_cases eq : f = c.pos
  · subst f
    have member : output s o ∈ packed s j := List.mem_map_of_mem (f := output s) m
    have hit := loaded_output ok member (k := c.pos-o.file) inside
    have zero : (output s o).output.nobits = false := disk
    rw [ite_eq_right (Bool.eq_false_iff.mp zero)] at hit
    have pos : offsetOf (segments b) (o.placed.addr + (c.pos-o.file)) =
        some (o.file + (c.pos-o.file)) := hit.1
    rw [Nat.add_sub_of_le left] at pos
    have same := offsetOf_injective (mapped (implements ok).1.1) off pos
    exact False.elim (active (same ▸ hole))
  · unfold Cell.stop
    omega

end LinkReference.ScriptPhdr
