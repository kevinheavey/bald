import LinkPicWriter

/-! Linux aligns the first mapping of an interpreter-free ET_DYN to
the largest PT_LOAD alignment. The bias is the difference between
that mapping and its first link-time address. Both must be aligned. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan

def loadAlignment (ps : List Program) :=
  ((ps.filter fun h => h.segment.kind == 1).map Program.align).foldl max page

def Aligned (j : Job) (l : Layout) (ps : List Program) : Prop :=
  let width := loadAlignment ps
  width ∣ 2^64 ∧
  (∃ h ∈ (ps.find? fun h => h.segment.kind == 1).toList, width ∣ h.segment.vaddr) ∧
  ∀ p ∈ j.parts, max 1 p.alignment ∣ width ∧
    max 1 p.alignment ∣ (atId l p.block.id).address

instance (j l ps) : Decidable (Aligned j l ps) := by
  unfold Aligned
  infer_instance

/-- At a first mapping aligned to the maximum PT_LOAD p_align,
subtracting its link-time address produces a compatible bias, even if
the kernel chose a lower address. -/
theorem Aligned.bias {j l ps} (ok : Aligned j l ps) {first : Program}
    (header : ps.find? (fun h => h.segment.kind == 1) = some first)
    {mapped : Nat} (chosen : loadAlignment ps ∣ mapped) :
    loadAlignment ps ∣ (mapped + 2^64 - first.segment.vaddr) % 2^64 := by
  obtain ⟨h,mem,aligned⟩ := ok.2.1
  rw [header,Option.toList_some,List.mem_singleton] at mem
  subst h
  exact (Nat.dvd_mod_iff ok.1).mpr (Nat.dvd_sub (Nat.dvd_add chosen ok.1) aligned)

/-- Wrapping the virtual address at 64 bits also handles a negative bias. -/
theorem Aligned.rebased {j l ps} (ok : Aligned j l ps) {p : Part} (mem : p ∈ j.parts)
    {bias : Nat} (aligned : loadAlignment ps ∣ bias) :
    max 1 p.alignment ∣ (bias + (atId l p.block.id).address) % 2^64 := by
  obtain ⟨width,base⟩ := ok.2.2 p mem
  exact (Nat.dvd_mod_iff (Nat.dvd_trans width ok.1)).mpr
    (Nat.dvd_add (Nat.dvd_trans width aligned) base)

/-- Only the header mapping needs the larger p_align. It has offset
zero, so no file padding or new load is needed. When the alignment
exceeds the usual image base, move this mapping to zero and carry
both program views and the section view of the GNU property with it. -/
def pieAlignment (j : Job) :=
  ((outputs j).map (fun s => s.placed.group.align)).foldl max page

def pieBase (j : Job) := origin - origin % pieAlignment j

def pieProperty (j : Job) (off : Nat) :=
  if j.propertyBytes.isEmpty then [] else
    let a := pieBase j + off
    let n := j.propertyBytes.length
    [Program.linear ⟨4,off,a,n,n⟩ 4 8,Program.linear ⟨0x6474e553,off,a,n,n⟩ 4 8]

def piePrograms (j : Job) (dyn : Base) (size : Nat) :=
  let off := noteStart j + 56
  [Program.linear ⟨1,0,pieBase j,beginAt j,beginAt j⟩ 4 (pieAlignment j)] ++
    (regions j).map Packing.Region.program ++
    [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16] ++
    (pieProperty j off ++ sectionNotes j ++
      attributePrograms j.options.riscvAttributes (fileEnd j)) ++
    [Program.linear ⟨2,dyn.file,dyn.address,size,size⟩ 6 8]

def pieOutputTables (j : Job) : OutputTables :=
  let off := noteStart j + 56
  let props := (propertySections j.propertyBytes off).map fun s =>
    {s with addr := pieBase j + off}
  {outputTables j off with
    allocated := (outputs j).map (Packing.linkedRow (outputs j) 0) ++
      (props ++ attributeSections j.options.riscvAttributes (fileEnd j))}

end LinkReference.Pic
