import LinkReferenceScriptAudit

/-! Check every requested LMA against a decoded PT_LOAD. Its file
extent covers the whole output, including alignment and final padding.
The proof uses no section headers, names or symbols from the image. -/
namespace LinkReference.Packing
open LinkObjects Relr.Elf

def Stored (ps : List Program) (g : Group) : Prop :=
  ∀ a ∈ g.requested, ∀ p ∈ g.load, ∃ h ∈ ps,
    let s := h.segment
    s.kind = 1 ∧ h.flags = g.perm ∧ s.vaddr ≤ a ∧
      h.physical + a = p + s.vaddr ∧ finish a g.parts g.padding ≤ s.vaddr + s.memsz ∧
      if g.zero then s.vaddr + s.filesz ≤ a else finish a g.parts g.padding ≤ s.vaddr + s.filesz

instance (ps g) : Decidable (Stored ps g) := by unfold Stored; infer_instance

/-- A script without an AT token has no independently requested LMA. -/
def PhysicalAt (j : Job) (ps : List Program) (size : Nat) : Prop :=
  ∀ src ∈ j.options.script, src.contains "AT" →
    ∀ p ∈ ScriptLayout.replay src j size, ∀ g ∈ p.groups, Stored ps g

instance (j ps size) : Decidable (PhysicalAt j ps size) := by unfold PhysicalAt; infer_instance

theorem stored {r : Region} {ps : List Program} {s : Placed}
    (inTable : r.program ∈ ps) (row : s ∈ r.sections)
    (fits : ∀ t ∈ r.sections, ∀ a ∈ t.group.requested, t.addr = a) : Stored ps s.group := by
  intro a req p load
  have same := Region.translation row fits
  have aeq := fits s row a req
  subst a
  have hv : s.group.requested = some s.addr := req
  have hp : s.group.load = some p := load
  simp only [Group.loadAt,hv,Option.isSome_some,ite_true,hp,Option.getD_some] at same
  obtain ⟨lo,hi,coverage⟩ := Region.spans row
  obtain ⟨_,back,endBound⟩ := r.extents
  refine ⟨r.program,inTable,rfl,Region.permissions row,lo,same,?_⟩
  simpa only [Region.program,Region.load,Placed.stop,Nat.add_sub_of_le back,
    Nat.add_sub_of_le (Nat.le_trans back endBound)] using And.intro hi coverage

theorem encoded_physical {j : Job} {b : ByteArray} {machine flags : Nat}
    (image : Executable j b machine flags) (fit : ScriptFit j) :
    PhysicalAt j (programs j) (ScriptLayout.tableSize b) := by
  intro src source _ p replayed
  rw [ScriptLayout.replayed image fit source] at replayed
  cases replayed
  intro g mem
  rw [← output_groups] at mem
  obtain ⟨s,row,rfl⟩ := List.mem_map.mp mem
  obtain ⟨reg,part⟩ := output_mem row
  refine stored (r := s.region) (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem reg)))) part ?_
  intro t mt
  exact fit.2.1 ⟨s.region,t,s.region.fileStop,rfl⟩
    (List.mem_flatMap.mpr ⟨_,reg,List.mem_map_of_mem mt⟩)

end LinkReference.Packing
