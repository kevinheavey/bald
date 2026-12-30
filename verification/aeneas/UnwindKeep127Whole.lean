import UnwindKeep127Collect
import FrameWholeWitness

/-! A static link, including registration. Both translated operations run with
the same parallelism setting. The caller models are those of the existing
object and writer witnesses. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case File)
open SystemLink.Stages (Listing)
open FrameRightsWitness (link context source id function)
open FrameShippedWitness (osec hdr layout)
open FrameWholeWitness (old before)
open FrameSections (bytes place)
namespace UnwindKeep127.Example

theorem bounds (f : File) : Bounds (link f) [function] where
  fits := by
    intro d m
    obtain rfl := List.mem_singleton.mp m
    change 0 ≤ (0 : Int) ∧ (0 : Int)+16 ≤ 16
    decide
  low := by
    intro d m a h
    obtain rfl := List.mem_singleton.mp m
    obtain rfl := Option.some.inj ((FrameWholeWitness.base_ f).symm.trans h)
    change 0x1000+16 < 2^63
    decide
  apart := by simp

theorem present (f : File) (x : Nat × Nat) (mem : x ∈ (link f).present)
    (named : SystemLink.Frames.named ((link f).data x.1) = true) : x.2 = 0x2000 := by
  obtain ⟨i,mi,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨a,p,rfl⟩ := Option.map_eq_some_iff.mp h
  have lt : i < 2 := List.mem_range.mp mi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have data : (link f).data 0 = FrameRightsWitness.code := by
      unfold Case.data
      change (if _ then FrameRightsWitness.code else if _ then FrameRightsWitness.code else FrameRightsWitness.code) = _
      split <;> [rfl; split <;> rfl]
    change SystemLink.Frames.named ((link f).data 0) = true at named
    rw [data] at named
    exact absurd named (by decide)
  · change ((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,2) : SystemLink.Meaning.Section)]? = some a at p
    rw [Std.HashMap.getElem?_insert_self] at p
    exact (Option.some.inj p).symm

theorem loaded {f : File} (facts : FrameRightsWitness.facts f.view = true) (quiet : f.view.writes f.bytes = [])
    (own : f.bytes = FrameRightsWitness.bytes) : FrameFilled.Mapped (link f) 0x2000 256 52 0x2040 320 1 := by
  have full : (link f).near 0x2000 84 = some 256 := by
    change f.view.offset f.bytes _ _ = _
    rw [own]; exact (FrameRightsWitness.starts facts).2
  have field := FrameRightsWitness.mapped own facts quiet
  exact mapped (Relr.Mapping.mapRange_shrink full (by decide))
    (Relr.Mapping.mapRange_subrange f.read.layout full 52 0 (by decide) (by decide))
    field.fixed field.machine field.header

theorem imageFile {f : File} (own : f.bytes = FrameRightsWitness.bytes) {image : FrameSections.Image}
    (done_ : bytes image = FrameWholeWitness.full) : FrameStored.IsFile (link f).bytes (bytes image) := by
  have same : FrameRightsWitness.bytes = LinkBytes.bytes FrameWholeWitness.full := by decide +kernel
  change FrameStored.IsFile f.bytes _
  rw [own,same,done_]
  intro k x h
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact FrameCopied.byte_at _ k lt

/-- The collector's nonempty result goes to the writer. Every function
reported by the claim has its own record in the opened file. -/
theorem whole (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    ∃ eh, ∃ (by_ : Frames) (f : File), ∃ after, ∃ l : Listing,
      bald_eh_frame.collect_with_policy (σ := FrameWitness.Modeled) par () FrameWitness.files FrameWitness.names FrameWitness.placements FrameWitness.gnu = ok (.Ok eh) ∧
      eh.frags.val = by_.frags.val.map FrameWholeLink.frag ∧ context.layout.eh.frags.val = by_.frags.val.map FrameServed.frag ∧
      eh.size.val = layout.eh.size.val ∧ by_.fde_count.val = 1 ∧ (eh.table ≠ .Omit → eh.fde_count.val = 1) ∧
      bald_output_apply_eh.write_eh_frame (σ := FrameShippedWitness.Modeled) par () preserve old files layout = ok (.Ok (),after) ∧
      File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧ FrameStored.IsFile (link f).bytes (bytes after) ∧
      SystemLink.Stages.described (link f).program (fun _ => true) = .ok [function] ∧ l.length = 1 ∧ l.Lists (link f) [function] := by
  obtain ⟨eh,ps,by_,out,run,frags,eq,same,table,seen,ownParts,result⟩ := collected par
  obtain ⟨ne,size,count⟩ := sizes result.made same
  have passed : context.layout.eh.frags.val = by_.frags.val.map FrameServed.frag := by rw [same]; rfl
  obtain ⟨f,opened,facts,quiet,own⟩ := FrameRightsWitness.opens
  obtain ⟨sect,walk⟩ := sectionFacts f seen
  have inputs : FrameAll.Inputs (link f) context (fun _ => source) (fun _ => 1) [(id,ps)] :=
    ⟨fun z m => by obtain rfl := List.mem_singleton.mp m; exact ⟨sect,ownParts⟩,FrameRightsWitness.one f⟩
  have few : (FrameMany.all [(id,ps)]).length ≤ [function].length := by
    rw [result.has.length_eq,FrameGather.fdes,List.filter_map,List.length_map]
    exact result.made.fdes.ge.trans count.le
  obtain ⟨after,ran,done_⟩ := FrameWholeWitness.writes_ par preserve files
  have file := imageFile own done_
  have len : (bytes old).length = 340 := by rw [FrameWholeWitness.old_bytes]; exact FrameWholeWitness.sizes.2
  have settled := FrameShippedWitness.settled par files old (by omega)
  have given : FrameBody.Given par () old files layout osec hdr context := by
    refine ⟨settled.room.space,settled.alone,settled.same,settled.sorts,settled.linked,settled.shared,⟨rfl,rfl⟩,settled.whole,.inl (by decide),?_⟩
    rw [FrameWholeWitness.old_bytes]
    exact (by decide +kernel : ∀ i < 52, before[0x100+i]? = some 0#u8)
  have lists_ := plain_lists (FrameBody.left given (by decide) ran (FrameBody.has file _ _ _ _)) FrameWrittenWitness.linked FrameWrittenWitness.static rfl inputs result ne .done
    ⟨size.symm,count.symm⟩ passed rfl (by decide) (by decide) (by decide) (loaded facts quiet own)
    (by
      intro _ x mem named
      have addr := present f x mem named
      obtain ⟨segment,near⟩ := FrameRightsWitness.starts facts
      rw [addr]
      refine ⟨rfl,84,segment,?_,by decide⟩
      change f.view.offset f.bytes _ _ = _
      rw [own]; exact near)
    FrameWholeWitness.described (bounds f)
    (by
      intro i lt named
      change i < 2 at lt
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact absurd named (by change ¬ SystemLink.Frames.named FrameRightsWitness.code = true; decide)
      · exact ⟨_,List.mem_singleton_self _,rfl,walk⟩)
    few (by decide +kernel)
  exact ⟨eh,by_,f,after,_,run,frags,passed,eq.trans size,count,fun t => by rw [table t,count],ran,opened,file,FrameWholeWitness.described,by simp,lists_⟩

/-- The function's record is one that `FrameAll.lists` can use (`live_keeps`). -/
theorem live_example (par : bald_par.Par) : ∃ f ps, File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧
    FrameAll.Keeps (link f) (fun _ => 1) [(id,ps)] (fun _ => true) function := by
  obtain ⟨_,ps,_,_,_,_,_,_,_,seen,_⟩ := collected par
  obtain ⟨f,opened,_⟩ := FrameRightsWitness.opens
  obtain ⟨_,walk⟩ := sectionFacts f seen
  have sections : ∀ i < (link f).program.atoms.size, SystemLink.Frames.named (link f).program.atoms[i]!.data = true →
      ∃ z ∈ ([(id,ps)] : Sections), 1 = i ∧ Walk (link f) (fun _ => true) i source z.2 := by
    intro i lt named
    change i < 2 at lt
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact absurd named (by change ¬ SystemLink.Frames.named FrameRightsWitness.code = true; decide)
    · exact ⟨_,List.mem_singleton_self _,rfl,walk⟩
  have keeps := live_keeps (cs := link f) (keep := fun _ => true) (at_ := fun _ => 1) (zs := [(id,ps)]) (src := fun _ => source) FrameWholeWitness.described (bounds f) sections function (List.mem_singleton_self _)
  exact ⟨f,ps,opened,keeps⟩

#print axioms whole
#print axioms live_example
end UnwindKeep127.Example
