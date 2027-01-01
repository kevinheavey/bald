import FrameWitness
import FrameCollected
import FrameObject

/-! The hypotheses of `FrameCollected.reference_records` can hold together for a real object file, about the crates that `bald-eh-frame` calls included. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open FrameObject
open FrameWitness (Modeled files names placements gnu at_ row rows data object placed)
namespace FrameCollectedWitness

def section_id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId := fun _ => ⟨0#u32,2#u32⟩

theorem holds : EhFrame.Holds file text data := ⟨by decide +kernel,by decide +kernel⟩

theorem opens {p : LinkObjects.Part} (id : p.block.id = 2) : FrameCollected.Read (σ := Modeled) files names placements [object_] kept section_id p at_ := by
  have file_ : p.block.id/LinkIndex.stride = 0 := by rw [id]; decide
  have sect : p.block.id%LinkIndex.stride = 2 := by rw [id]; decide
  refine ⟨rfl,fun b f t here is there_ => ?_⟩
  rw [file_] at here
  obtain rfl : object_ = b := by simpa using here
  obtain rfl := Except.ok.inj (reads.symm.trans is)
  rw [sect] at there_
  obtain rfl := Option.some.inj (section_.symm.trans there_)
  have w := words
  simp only [Prod.mk.injEq] at w
  obtain ⟨a,b,c,_,_⟩ := w
  obtain ⟨n1,n2,n3⟩ := FrameWitness.numbers
  refine ⟨object,placed,data,.Full rows,file,[row],fun _ => 1,object.sections.val[2]'(by decide),FrameWitness.read,rfl,rfl,by simp [object,at_,Slice.index_usize],
    ⟨FrameWitness.table,by decide,?_,by simp [FrameWitness.object]⟩,same,holds,by decide,?_,?_,by simp [object,placed]⟩
  · intro r m; cases List.mem_singleton.mp m; rw [n1]; exact ⟨FrameWitness.named,by decide⟩
  · intro i y named kind
    obtain ⟨rfl,_,home⟩ := symbol named kind
    exact ⟨by decide,by rw [home,file_]; simp [FrameSource.drops,placed,bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED,kept]⟩
  · rw [offsets]
    exact .cons ⟨n3.trans a.symm,n1.trans c.symm,n2.trans b.symm⟩ .nil

/-- **All hypotheses of `reference_records` hold for this link**: the collector returns the header and the function's record, where the reference has them. -/
theorem collected (par : bald_par.Par) {p : LinkObjects.Part} (id : p.block.id = 2) (gave : FrameReads.Gave [object_] p [record]) :
    ∃ eh fs, collect_with_policy (σ := Modeled) par () files names placements gnu = ok (.Ok eh) ∧ eh.frags.val = fs.map FrameWholeLink.frag ∧ fs.length = 2 ∧
      List.Forall₂ (FrameRecords.Shown [object_] [p] kept section_id places) fs (FrameImage.spots 0 (FrameRecords.pieces places [record])) ∧
      eh.size.val = 52 ∧ (eh.table ≠ .Omit → eh.fde_count.val = 1) := by
  obtain ⟨sections,inputs,one⟩ := FrameWitness.inputs par
  obtain ⟨eh,run,is⟩ := FrameCollected.reference_records FrameWitness.section_linked FrameWitness.output_linked rfl FrameWitness.serial FrameWitness.parallel par ()
    files names placements gnu FrameWitness.boxes FrameWitness.collects inputs (.cons gave .nil) (by rw [one]; exact .cons (opens id) .nil) (by simp) (by simp; scalar_tac) places
  have all : ([[record]].flatten.filter fun r => kept r.code) = [record] := by simp [record,kept]
  simp only [all,List.cons_ne_nil,ite_false] at is
  obtain ⟨fs,frags,shown,size,count⟩ := is
  exact ⟨eh,fs,run,frags,shown.length_eq,shown,size,count⟩

/-- The reference takes such a link. -/
theorem gathers (par : bald_par.Par) : ∃ i ps a p eh, decodeWith [object_] [] {} .runtime = .ok (i,ps,a) ∧ p ∈ ps ∧ FrameReads.Gave [object_] p [record] ∧
    collect_with_policy (σ := Modeled) par () files names placements gnu = ok (.Ok eh) ∧ eh.size.val = 52 := by
  obtain ⟨i,ps,a,p,run,mem,_,id,gave⟩ := taken
  obtain ⟨eh,_,ran,_,_,_,size,_⟩ := collected par id gave
  exact ⟨i,ps,a,p,eh,run,mem,gave,ran,size⟩

#print axioms gathers
end FrameCollectedWitness
