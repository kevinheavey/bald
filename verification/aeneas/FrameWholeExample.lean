import FrameObject
import FrameWitness

/-! The collector for the link of [FrameWitness](FrameWitness.lean), whose one input is the object file of [FrameObject](FrameObject.lean). -/
open Aeneas Aeneas.Std Result bald_eh_frame
open FrameObject (object_ file text info)
open FrameWitness (Modeled files names placements gnu at_ row rows data object placed)
namespace FrameWholeExample

theorem holds : EhFrame.Holds file text data := ⟨by decide +kernel,by decide +kernel⟩

/-- **The collector finds the function's description** (`finds`), **and returns a plan of 52 bytes with it** (`whole_link`). -/
theorem collected_example (par : bald_par.Par) : ∃ eh is, is.length = 1 ∧ FrameParsed.Told (LinkBytes.bytes file) info text (fun s => s == 2) 24 [128] is ∧
    collect_with_policy (σ := Modeled) par () files names placements gnu = ok (.Ok eh) ∧ (eh.table ≠ .Omit → eh.fde_count.val = 1) := by
  obtain ⟨n1,n2,n3⟩ := FrameWitness.numbers
  have w := FrameObject.words
  simp only [Prod.mk.injEq] at w
  obtain ⟨a,b,c,_⟩ := w
  obtain ⟨is,told,finds⟩ := FrameWholeLink.finds (p := gnu) (rs := [row]) (home := fun _ => 1) FrameWitness.section_linked FrameWitness.read rfl rfl
    ⟨FrameWitness.table,by decide,(fun r m => by cases List.mem_singleton.mp m; rw [n1]; exact ⟨FrameWitness.named,by decide⟩),by simp [FrameWitness.object]⟩ holds (by decide) (fun s => s == 2)
    (fun i sym named kind => by
      obtain ⟨rfl,_,home⟩ := FrameObject.symbol named kind
      exact ⟨by decide,by rw [home]; simp [FrameSource.drops,placed,bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED]⟩)
    (.cons ⟨n3.trans (by rw [FrameObject.same]; exact a.symm),n1.trans (by rw [FrameObject.same]; exact c.symm),n2.trans (by rw [FrameObject.same]; exact b.symm)⟩ .nil)
    (by rw [FrameObject.same]; exact FrameObject.valid) true (fun _ => FrameWitness.tracked)
  obtain ⟨sections,inputs,one⟩ := FrameWitness.inputs par
  have one_ : is.length = 1 := by obtain ⟨_,_,rfl,_,_,_,rfl⟩ := told; rfl
  let x : FrameSerial.Input CieKey := ⟨FrameWholeLink.ident at_,⟨0#u32,27#u8,false⟩,24#usize,FrameSource.key data,is⟩
  obtain ⟨eh,by_,run,made,_,_,count⟩ := FrameWholeLink.whole_link (Held := FrameTrack.Counts) FrameWitness.output_linked rfl FrameWitness.serial FrameWitness.parallel par () files names placements gnu
    (fun _ => FrameTrack.ends FrameWitness.boxes FrameWitness.collects) inputs
    (by rw [one]; intro s m; cases List.mem_singleton.mp m; exact ⟨object,object.sections.val[2]'(by decide),data,FrameWitness.read.file,by simp [object,at_,Slice.index_usize],rfl⟩)
    (xs := [x]) (by rw [one]; exact .cons finds .nil)
    (by
      have : x.kept.length ≤ 1 := by unfold FrameSerial.Input.kept FrameParse.kept; rw [List.length_map,← one_]; exact List.length_filter_le _ _
      simp only [FrameWholeLink.count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      split <;> omega) (by rw [one]; simp; scalar_tac)
  refine ⟨eh,is,one_,told,run,fun t => ?_⟩
  obtain ⟨out,good,_,fdes,_⟩ := made
  obtain ⟨i,_,rfl,_,_,⟨sym,at_sym,stays⟩,rfl⟩ := told
  rw [FrameObject.same,show Relr.Elf.number object_ (128+12) 4 = 1 from c] at at_sym
  have row := congrArg (·[1]?) FrameObject.symbols
  simp only [Array.getElem?_map,at_sym] at row
  have sect : sym.sect = 1 := congrArg (·.2.2) (Option.some.inj row)
  have stays : i.stays = true := by rw [stays,sect]; rfl
  have len := congrArg List.length fdes
  unfold FrameGather.fdes at len
  rw [List.filter_map,List.length_map] at len
  rw [count t,good.fdes]
  refine len.trans ?_
  simp [x,FrameSerial.Input.live,FrameSerial.Input.kept,FrameParse.kept,stays]

#print axioms collected_example
end FrameWholeExample
