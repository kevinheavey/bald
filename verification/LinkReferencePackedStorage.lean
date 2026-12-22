import LinkReferenceRuntime
import LinkReferencePackedProofs

/-! Recover the loader view of every byte of a packed input, including
literal bytes that are not covered by a relocation. -/
namespace LinkReference
open LinkObjects LinkPlan Relr.Elf Relr.Mapping

def LoadedPart (b : ByteArray) (p : Part) (base : Base) : Prop :=
  ∀ i < p.size, let a := base.address + i
    if p.zeroFill then offsetOf (segments b) a = none ∧ loadedByte (segments b) (bytes b) a = some 0
    else offsetOf (segments b) a = some (base.file+i) ∧
      loadedByte (segments b) (bytes b) a = some (bytes b (base.file+i))

theorem Houses.stored {p : Part} {base : Base} {h : Program} {b : ByteArray}
    (house : Houses p base h) (mem : h ∈ loads b) (ok : layoutOk (segments b) b.size) :
    LoadedPart b p base := by
  obtain ⟨kind,_,lo,span,_⟩ := house
  intro i inside a
  have seg : h.segment ∈ segments b := List.mem_map_of_mem mem
  split
  · rename_i zero
    rw [ite_eq_left zero] at span
    exact bss ok seg kind (Nat.le_trans span.1 (Nat.le_add_right ..))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) span.2.1) _
  · rename_i backed
    rw [ite_eq_right backed] at span
    obtain ⟨hi,file⟩ := span
    rw [coordinate,ite_eq_right (show p.size ≠ 0 by omega)] at file
    apply loaded_range ok _ (bytes b) i inside
    exact (certified_iff ok).mpr ⟨_,seg,kind,lo,by omega,hi,file.symm⟩

theorem input_stored {j : Job} {l : Layout} {b : ByteArray} {machine : Nat}
    (ok : Mapping j l b machine) {p : Part} (selected : p ∈ j.parts) :
    LoadedPart b p (atId l p.block.id) := by
  by_cases zero : p.size = 0
  · simp [LoadedPart,zero]
  obtain ⟨_,mem,h⟩ := (ok.2.2.2.2 p selected).load (by omega)
  exact h.stored mem (mapped ok)

/-- The automatic header writer uses the output section's own region,
even when a script renamed or reordered the original inputs. -/
theorem packed_storage {r : Request} {j : Job} {b : ByteArray}
    (ok : prepare r = .ok j) (image : Executable j b) {p : Part} (selected : p ∈ j.parts) :
    ∃ z ∈ slots j, z.part = p ∧ (outputs j)[z.index]? = some z.output ∧
      atId (layout j) p.block.id = z.base ∧ z.output.region.program ∈ loads b ∧
      Houses p z.base z.output.region.program ∧ LoadedPart b p z.base ∧
      let i := z.index + 1
      let h := OutputTables.allocatedHeader (Packing.linkedRow (outputs j) 0 z.output)
      readHeader b (outputTables j).decoded i = .ok (h.name,h.sectionAt i,h.addr,h.alignment) ∧
      max 1 p.alignment ≤ h.alignment ∧ h.addr % h.alignment = 0 := by
  obtain ⟨z,mem,rfl⟩ := slot_for selected
  obtain ⟨load,addr,perms,lo,span,hit⟩ := image_load image z mem
  have house : Houses z.part z.base z.output.region.program := by
    refine ⟨rfl,perms,lo,?_,hit⟩
    cases e : z.part.zeroFill <;> simp only [e,Bool.false_eq_true,ite_true,ite_false] at span ⊢
    · exact ⟨span.1,congrArg (coordinate z.part) span.2⟩
    · have safe := (supported ok).2.1.1.2 _ (slot_span mem).1
      exact ⟨span.1,span.2.1,safe.zeroAt span.1 span.2.1⟩
  obtain ⟨row,_,_,width,aligned,_⟩ := packed_section ok image mem
  have storage := house.stored load (mapped (implements image (supported ok)).1)
  exact ⟨z,mem,rfl,(slot_section mem).1,addr,load,house,storage,row,width,aligned⟩

end LinkReference
