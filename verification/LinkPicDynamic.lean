import LinkPicWriter

/-! Relate the dynamic directory's virtual address, file offset and
physical address to the writable load that carries its bytes. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan

/-- PT_DYNAMIC is a view of the generated .dynamic section. A script
may choose a separate load address, even within a larger data load. -/
def dynamicView (os : List Packing.OutputSection) (dyn : Base) (size : Nat) : Program :=
  let row := os.find? fun o => o.placed.group.name == LinkReserved.ascii ".dynamic"
  let physical := (row.map fun o => o.placed.group.loadAt dyn.address).getD dyn.address
  ⟨⟨2,dyn.file,dyn.address,size,size⟩,6,8,physical⟩

def dynamicProgram (j : Job) := dynamicView (outputs j)

/-- The two programs must translate the entire table to the same
file bytes and physical addresses, independently of section headers. -/
def DynamicLoad (d p : Program) :=
  let t := d.segment
  let s := p.segment
  t.kind = 2 ∧ d.flags = 6 ∧ d.align = 8 ∧ 0 < t.filesz ∧ t.filesz = t.memsz ∧
    s.kind = 1 ∧ p.flags = 6 ∧ s.vaddr ≤ t.vaddr ∧ t.vaddr + t.filesz ≤ s.vaddr + s.filesz ∧
    t.offset + s.vaddr = s.offset + t.vaddr ∧ d.physical + s.vaddr = p.physical + t.vaddr

instance (d p) : Decidable (DynamicLoad d p) := by unfold DynamicLoad; infer_instance

def DynamicMapped (ps : List Program) :=
  ∃ d ∈ ps, ∃ p ∈ ps, DynamicLoad d p

instance (ps) : Decidable (DynamicMapped ps) := by unfold DynamicMapped; infer_instance

end LinkReference.Pic
