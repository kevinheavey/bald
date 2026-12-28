import DriverWriteJoin
import DriverEntryPairExamples
import DriverSignedDispControls

/-! Read the same GNU entry and PC32 field from the dispatched file.
The section job pauses between its last copy and the four patch stores. -/
namespace DriverWriteJoin
open LinkReference.Equivalence DriverPositiveExample DriverSignedDisp
open DriverRouteEvidence.Witness (args)
open DriverJobPair DriverJobJoin LinkRoutes
open Relr.Elf (bytes number)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem readSlice (b : ByteArray) (start stop p n : Nat)
    (bound : start + p + n ≤ stop) :
    number b (start+p) n = number (b.extract start stop) p n := by
  unfold number Relr.Store.read
  apply congrArg _
  apply List.map_congr_left
  intro i m
  have lt := List.mem_range.mp m
  have get (a : ByteArray) (j : Nat) : bytes a j = (a.data[j]?.map (·.toNat)).getD 0 := by
    by_cases h : j < a.size
    · rw [Array.getElem?_eq_getElem (show j < a.data.size from h)]
      simp [bytes,h,ByteArray.get]
    · rw [Array.getElem?_eq_none (show a.data.size ≤ j from Nat.le_of_not_lt h)]
      simp [bytes,h]
  rw [get,get,ByteArray.data_extract,Array.getElem?_extract,Nat.add_assoc]
  split
  · rfl
  · rename_i outside
    have within : start + (p + i) < stop := by
      rw [← Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) bound
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt fun h =>
      outside (Nat.lt_sub_iff_add_lt'.mpr (Nat.lt_min.mpr ⟨within,h⟩)))]

/-- All four copies are the writer's original atom bytes at their file
offsets. The patch uses the actual RELA field and its signed insertion. -/
theorem inputs (b : ByteArray) :
    let x := PC.image
    let f := x.fieldOf 0 (Controls.row (-4)) pc
    file.inputs = ([0,3,1,4].map fun i =>
      (x.layout.offsets[i]!,x.plan.atoms[i]!.data.data)) ++
      [(x.layout.offsets[0]! + f.reloc.offset,payload x.machine f.rule b 4099 f.value)] := by
  obtain ⟨_,off,_,val,_,_,_⟩ := Controls.live
  dsimp only
  rw [val,PC.image_machine]
  change copies ++ [patch] = _ ++ [(PC.image.layout.offsets[0]! + (Controls.row (-4)).offset,
    payload .x86 pc b 4099 1)]
  rw [off]
  simp only [payload,show pc.width = 4 from rfl,DriverSignedDisp.insert]
  kernel_rfl

theorem splitTrace :
    Mixed file.queue (stores (events file 11)) ∧
    indices (events file 11) =
      List.replicate 64 4 ++ List.replicate 11 0 ++ List.replicate 224 4 ++
        List.replicate 4 0 ++ List.replicate 505 3 :=
  ⟨DriverJobPair.mixed file 11,by kernel_rfl⟩

theorem slices (k : Nat) :
    (output k).extract 0 64 = file.elf ∧
    (output k).extract 64 288 = file.phdr ∧
    (output k).extract 4099 4103 = ⟨#[1,0,0,0]⟩ ∧
    (output k).extract 8272 8282 = tables.strings := by
  obtain ⟨_,eq,r⟩ := run k
  rw [output,eq]
  obtain ⟨elf,ph⟩ := finalHeaders checked r
  rw [checked.phdr] at ph
  exact ⟨elf,ph,finalInput checked r (before := copies) (p := 4099) (d := patch.2)
    rfl (by decide),r.slices (8272,tables.strings) (.tail _ List.mem_cons_self)⟩

theorem observed (k : Nat) :
    number (output k) 24 8 = 0x401000 ∧ number (output k) 4099 4 = 1 := by
  obtain ⟨elf,_,disp,_⟩ := slices k
  constructor
  · exact (readSlice (output k) 0 64 24 8 (by decide)).trans (by rw [elf]; kernel_rfl)
  · refine (readSlice (output k) 4099 4103 0 4 (by decide)).trans ?_
    rw [disp]
    decide

theorem programHeaders (k : Nat) :
    (output k).extract 64 288 = PC.lead.extract 64 288 := by
  rw [(slices k).2.1]
  -- Compare the lists directly so the kernel need not build the extracted array.
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract,Array.toList_extract]
  kernel_rfl

theorem agreement :
    referenceFor (.driver "ld.bfd") PC.files args = some PC.own ∧
    PC.case.near 0x401003 4 = some 4099 ∧ number PC.first 67 4 = 0 ∧
    number (output 11) 24 8 = number PC.own 24 8 ∧
    number (output 11) 4099 4 = number PC.own 4099 4 ∧
    (output 11).extract 4099 4103 = PC.own.extract 4099 4103 := by
  obtain ⟨near,num,_⟩ := PC.LoadPair.displacement
  rw [PC.file_is] at num
  obtain ⟨_,_,_,val,_,zero,live⟩ := Controls.live
  rw [PC.refers,Option.map_some,val,PC.image_machine] at live
  refine ⟨PC.bfd.2.1,near,zero,(observed 11).1.trans PC.entryAgreement.2.2.2.1.symm,
    (observed 11).2.trans num.symm,?_⟩
  rw [(slices 11).2.2.1,Option.some.inj live]
  change _ = payload .x86 pc PC.own 4099 1
  simp only [payload,show pc.width = 4 from rfl,DriverSignedDisp.insert]
  rfl

/-- Move only the caller copy to the end of the job. The layout still
checks, but the copy restores the original zero displacement. -/
noncomputable def lateCopy : DriverReplayTail.Static :=
  {file with inputs := file.inputs.tail ++ file.inputs.take 1}

theorem lost :
    lateCopy.Checked ∧
    number (schedule lateCopy 11 8712 lateCopy.queue) 4099 4 = 0 ∧
    joined (jobs file.queue) (events lateCopy 11) = false := by
  have h : lateCopy.Checked := by
    refine ⟨checked.layout,checked.files,checked.split,checked.extent,?_,checked.frames,
      checked.notes,checked.elf,checked.phdr,checked.symbols,checked.strings⟩
    intro q m
    apply checked.inputs q
    exact (List.mem_append.mp m).elim List.mem_of_mem_tail List.mem_of_mem_take
  refine ⟨h,?_,?_⟩
  · obtain ⟨_,eq,r⟩ := DriverJobPair.replay lateCopy 11 h mapped
    have last := finalInput h r (before := file.inputs.tail) (p := 4096)
      (d := ⟨#[72,141,5,0,0,0,0,195]⟩) rfl (by decide)
    change number (schedule lateCopy 11 lateCopy.plan.size lateCopy.queue) 4099 4 = 0
    rw [eq]
    refine (readSlice _ 4096 4104 3 4 (by decide)).trans ?_
    refine (congrArg (fun a => number a 3 4) last).trans ?_
    decide
  · apply Bool.eq_false_iff.mpr
    intro ok
    have e := (history_eq ok 0).symm.trans (history_eq (complete lateCopy 11) 0)
    exact absurd e (by decide)

#print axioms inputs
#print axioms splitTrace
#print axioms slices
#print axioms observed
#print axioms programHeaders
#print axioms agreement
#print axioms lost
end DriverWriteJoin
