import DriverPCNumberExamples
import DriverNoSlotPC

/-! The row read from a.o is the entire empty-slot obligation for the
two-object PC32 command. Keep the row index distinct from the byte offset. -/
namespace LinkReference.Equivalence.DriverLivePcWitness
open SystemLink SystemLink.Stages
open DriverPositiveExample.PC (program files a)
open DriverPCNumber (Direct numbered)
open DriverPCNumber.Examples (chosen src dst code target pc32 allRows livePair sourceCode)
open DriverNoSlotPC (unchanged)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable abbrev scanInput := program.grown []

/-- Enumerate exactly the original rows consulted by Enough, with all
atoms kept. For this input even the order agrees with both file tables. -/
theorem sameRows :
    (scanInput.atoms.toList.flatMap fun x =>
      (Slots.source scanInput x).relocs.toList.zipIdx.map fun (r,n) =>
        (x.file,x.data.index,n,r)) = numbered chosen := by
  rw [allRows]
  kernel_rfl

theorem onlyUse {x : Atom} {n : Nat} {r : Reloc} (mem : x ∈ scanInput.atoms)
    (row : (Slots.source scanInput x).relocs[n]? = some r) :
    (x.file,x.data.index,n,r) = (0,1,0,pc32) := by
  apply List.mem_singleton.mp
  rw [← allRows,← sameRows]
  refine List.mem_flatMap.mpr ⟨x,Array.mem_toList_iff.mpr mem,
    List.mem_map.mpr ⟨(r,n),?_,rfl⟩⟩
  rw [List.mem_zipIdx_iff_getElem?,Array.getElem?_toList]
  exact row

/-- Discharge each in-bounds lookup using the numbered row and its
cross-file binding. No coverage or scan-success premise is needed. -/
theorem emptySlots : Slots.Enough scanInput {} unchanged (fun _ => true) := by
  intro x mem _ n lt
  have use := onlyUse mem (Array.getElem?_eq_getElem lt)
  simp only [Prod.mk.injEq] at use
  obtain ⟨file,_,_,reloc⟩ := use
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,place⟩ := livePair
  apply DriverNoSlotPC.serves {} (by kernel_rfl)
  have bound : scanInput.plan.place (scanInput.link.key 0 pc32.symbol) = .inside 1 1 0 := place
  simp only [DriverNoSlotPC.direct,getElem!_pos (Slots.source scanInput x).relocs n lt,reloc,file,bound]
  kernel_rfl

/-- Exhibit the nonempty obligation at the same index in the ELF
directory, numbered files and slot source. The definition is atom 3. -/
theorem witness :
    ∃ f g, Direct files program 0 src a f ∧ Direct files program 1 dst SystemExample.b g ∧
      (directoryRows src.bytes src.bytes f f 1)[0]? = some pc32 ∧
      (0,1,0,pc32) ∈ numbered chosen ∧
      scanInput.atoms[0]? = some ⟨0,code⟩ ∧ scanInput.atoms[3]? = some ⟨1,target⟩ ∧
      (Slots.source scanInput ⟨0,code⟩).relocs[0]? = some pc32 ∧
      scanInput.plan.place (scanInput.link.key 0 pc32.symbol) = .inside 1 1 0 ∧
      Slots.serves scanInput {} unchanged ⟨0,code⟩ 0 = true ∧
      Slots.Enough scanInput {} unchanged (fun _ => true) := by
  obtain ⟨f,g,h,t,_,_,_,_,first,last,row,read,_,place⟩ := livePair
  have atoms : scanInput.atoms = program.atoms := by kernel_rfl
  rw [← atoms] at first last
  have original : Slots.source scanInput ⟨0,code⟩ = code := by kernel_rfl
  have numberedRow := DriverPCNumber.numbered_mem h.slot sourceCode row
  rw [← original] at row
  refine ⟨f,g,h,t,read,numberedRow,first,last,row,place,?_,emptySlots⟩
  exact emptySlots _ (Array.mem_of_getElem? first) rfl 0 (Array.getElem?_eq_some_iff.mp row).1

#print axioms sameRows
#print axioms onlyUse
#print axioms emptySlots
#print axioms witness
end LinkReference.Equivalence.DriverLivePcWitness
