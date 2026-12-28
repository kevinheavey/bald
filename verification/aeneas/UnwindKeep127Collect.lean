import UnwindKeep127Lists
import FrameRightsWitness
import FrameServedWitness

/-! Follow the same walk through to the collector. The independent object reader
identifies its two fragments, without fixing the walk's CIE key or FDE bit. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (File)
open FrameRightsWitness (link context source id input header record function)
open FrameWitness (files names placements gnu at_ object)
open bald_eh_frame (CieKey collect_with_policy)
namespace UnwindKeep127.Example

abbrev Observed (ps : FrameAnyLink.Parts) :=
  List.Forall₂ (FrameFile.Tells FrameWitness.data FrameWitness.reads gnu.pic
    (FrameLive.stays (FrameAny.here source fun _ => 1) (fun _ => none) (fun _ => false) object.first_global.val false)
    (FrameAny.Is source)) FrameWitness.found.toList ps

theorem sectionFacts (f : File) {ps} (seen : Observed ps) :
    FrameComes.Section (link f) context (fun _ => source) 1 id ps ∧ Walk (link f) (fun _ => true) 1 source ps := by
  have read := FrameWitness.records
  unfold Observed at seen
  rw [FrameRightsWitness.found_] at read seen
  have usual := FrameRightsWitness.usual f
  constructor
  · refine ⟨⟨input,#[header,record],gnu.pic,FrameLive.stays (FrameAny.here source fun _ => 1) (fun _ => none) (fun _ => false) object.first_global.val false,
      FrameRightsWitness.read f,rfl,by rw [FrameRightsWitness.data_]; exact read,?_,?_,?_⟩,
      by rw [FrameRightsWitness.data_]; rfl⟩
    · rw [FrameRightsWitness.data_]; exact seen
    · intro h m cie
      simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact ⟨fun x m => by simp [header] at m,usual.encodes⟩
      · cases cie
    · intro r mr h mh none_ own x subject _
      simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at mr mh
      rcases mh with rfl | rfl
      · rcases mr with rfl | rfl
        · cases own
        · obtain rfl : {offset := 32, code := 2, symbol := 1, addend := 0} = x := by
            simpa [SystemLink.Frames.Record.subject,record] using subject
          exact ⟨FrameRightsWitness.reaches f,usual⟩
      · cases none_
  · refine ⟨by change FrameWitness.reads.code = false; decide,
      #[header,record],gnu.pic,fun _ => 1,fun _ => none,fun _ => false,read,seen,?_⟩
    intro r m fde x subject s sym code off placed _
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · cases fde
    obtain rfl : {offset := 32, code := 2, symbol := 1, addend := 0} = x := by
      simpa [SystemLink.Frames.Record.subject,record] using subject
    obtain rfl : s = 1#u32 := UScalar.eq_of_val_eq sym
    change FrameRightsWitness.program.link.place (FrameRightsWitness.program.link.key 0 1) = _ at placed
    rw [FrameRightsWitness.key_,FrameRightsWitness.place_] at placed
    cases code
    cases placed
    refine ⟨?_,?_⟩
    · rw [Retained,ite_eq_left (by decide)]
      exact ⟨rfl,rfl,⟨0xffffffff#u32,0#u64⟩,by simp [source,FrameWitness.placed],by decide +kernel⟩
    · change FrameRightsWitness.program.plan.kind (FrameRightsWitness.program.link.key 0 1) ≠ 10
      rw [FrameRightsWitness.key_,FrameRightsWitness.kind_.1]; decide

/-- Both calls are to the same translated function. The representation
change of a fragment between its crate and its caller is injective. -/
theorem fragments {par : bald_par.Par} {eh} (ran : collect_with_policy (σ := FrameWitness.Modeled) par () files names placements gnu = ok (.Ok eh))
    {fs} (frags : eh.frags.val = List.map FrameWholeLink.frag fs) :
    fs = FrameServedWitness.collected ∧ eh.size.val = 52 := by
  obtain ⟨_,_,_,_,_,_,_,index,gave⟩ := FrameObject.taken
  obtain ⟨_,_,also,other,_,shown,size,_⟩ := FrameCollectedWitness.collected par index gave
  rw [ran] at also
  simp only [ok.injEq,core.result.Result.Ok.injEq] at also
  cases also
  rw [FrameServedWitness.only_ index shown] at other
  refine ⟨(List.map_inj_right ?_).mp (frags.symm.trans other),size⟩
  rintro ⟨⟨_,_⟩,_,_,_,a⟩ ⟨⟨_,_⟩,_,_,_,b⟩ eq
  cases a <;> cases b <;> simp [FrameWholeLink.frag,FrameWholeLink.kind] at eq <;> simp_all

abbrev Frames := _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := FrameParsed.Shipped)

/-- Count FDEs from the actual fragment kinds. -/
theorem sizes {by_ : Frames} {out : List (FrameGather.Item CieKey × Nat)}
    (made : FrameGather.Collected by_ out) (fs : by_.frags.val = FrameServedWitness.collected) :
    out ≠ [] ∧ by_.size.val = 52 ∧ by_.fde_count.val = 1 := by
  have draws := made.frags
  rw [fs] at draws
  have two : out.length = 2 := draws.length_eq.symm
  have ne : out ≠ [] := by intro h; rw [h] at two; cases two
  have eq := (FrameDrawn.sized made ne).2
  rw [fs] at eq
  refine ⟨ne,eq,?_⟩
  rw [made.fdes]
  unfold FrameServedWitness.collected at draws
  match out, draws with
  | [a,b], .cons x (.cons y .nil) =>
    have left := x.2.2.2
    have right := y.2.2.2
    have no : FrameGather.isFde a.1.record = false := by
      cases e : FrameGather.isFde a.1.record with
      | false => rfl
      | true => rw [ite_eq_left e] at left; obtain ⟨_,h,_⟩ := left; cases h
    have yes : FrameGather.isFde b.1.record = true := by
      cases e : FrameGather.isFde b.1.record with
      | true => rfl
      | false => rw [ite_eq_right (by simp [e])] at right; obtain ⟨_,h,_⟩ := right; cases h
    simp [no,yes]

theorem collected (par : bald_par.Par) :
    ∃ eh ps, ∃ by_ : Frames, ∃ out, collect_with_policy (σ := FrameWitness.Modeled) par () files names placements gnu = ok (.Ok eh) ∧
      eh.frags.val = by_.frags.val.map FrameWholeLink.frag ∧ eh.size.val = by_.size.val ∧ by_.frags.val = FrameServedWitness.collected ∧
      (eh.table ≠ .Omit → eh.fde_count = by_.fde_count) ∧ Observed ps ∧ FrameMixed.Owned [] ps ∧ FrameAll.Result [(id,ps)] by_ out := by
  obtain ⟨sections,inputs,one⟩ := FrameWitness.inputs par
  obtain ⟨ps,tells,finds⟩ := FrameWitness.walked
  have there : ∀ s ∈ sections.val, FrameOutput.There (σ := FrameWitness.Modeled) files s := by
    rw [one]
    intro s m
    cases List.mem_singleton.mp m
    exact ⟨object,object.sections.val[2]'(by decide),FrameWitness.data,FrameWitness.read.file,by simp [object,at_,Slice.index_usize],rfl⟩
  have few : FrameAnyLink.count [ps] < 4294967295 := by
    have len := tells.length_eq
    rw [FrameRightsWitness.found_] at len
    change 2 = ps.length at len
    simp [FrameAnyLink.count,← len]
  obtain ⟨eh,by_,out,ran,made,linked,has,from_,fs,_,count⟩ :=
    FrameAnyLink.any_link FrameWitness.output_linked rfl FrameWitness.serial FrameWitness.parallel par () files names placements gnu
      (fun _ => FrameTrack.ends FrameWitness.boxes FrameWitness.collects) inputs there (xs := [ps])
      (by rw [one]; exact .cons finds .nil) few (by rw [one]; scalar_tac)
  rw [one] at has from_
  obtain ⟨same,size⟩ := fragments ran fs
  obtain ⟨_,_,_,_,_,_,_,_,gives,_⟩ := finds
  exact ⟨eh,ps,by_,out,ran,fs,size.trans (sizes made same).2.1.symm,same,count,tells,gives.2.1,made,linked,has,from_⟩

#print axioms sectionFacts
#print axioms collected
end UnwindKeep127.Example
