import CieAccepts
import FrameAny
import FrameMany
import FrameWholeLink

/-! `collect_with_policy` for sections with any headers and any relocations, in GNU mode: `FrameWholeLink` without the form of the sections. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open bald_input_types (InputSectionId)
open FrameWholeLink (ident frag Same Serial Parallel key_same bytes_few)
namespace FrameAnyLink
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The parts of a section, as the walk finds them. -/
abbrev Parts := List (FrameMixed.Part CieKey)

/-- `parse_section` found these parts in the section `s`, and nothing of it is rewritten. `FrameAny.section_exact` gives this. -/
def Finds (Held : Nat → bald_eh_frame_plan.Tracker → Prop) (track : Bool) (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (placements : Slice (Slice bald_layout_placement.Placement)) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (s : InputSectionId) (ps : Parts) : Prop :=
  ∃ obj recs keys after proof, Slice.index_usize files (UScalar.cast .Usize s.file) = ok obj ∧
    parse_section (σ := σ) track files resolution placements s obj p = ok (.Ok (FrameSection.records recs,keys,after,proof)) ∧
    (after.relative = false ∧ after.opaque = false) ∧ FrameMany.Gives (ident s,ps) (ident s,recs,keys) ∧
    ∀ t, proof = some t → Held (ps.map FrameMixed.Part.seen).sum t

/-- The number of records that the parts can give. -/
def count (xs : List Parts) : Nat := (xs.map List.length).sum

theorem left_few {ps : Parts} {rs : List _root_.bald_eh_frame_collect.Rec} {ks : List CieKey}
    (left : FrameMixed.Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) rs ks) : rs.length ≤ ps.length := by
  have picked : ∀ {live a b}, FrameMixed.Picks live a b → b.length ≤ a.length := by
    intro live a b h
    induction h with
    | nil => exact Nat.le_refl _
    | drop _ _ _ ih => simp only [List.length_cons]; omega
    | keep _ _ _ _ ih => simp only [List.length_cons]; omega
  have out : ∀ ps : Parts, (ps.flatMap FrameMixed.Part.out).length ≤ ps.length := by
    intro ps
    induction ps with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      have : p.out.length ≤ 1 := by cases p <;> simp [FrameMixed.Part.out]; split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega
  unfold FrameMixed.Left at left
  split at left
  · rw [left.1]; simp
  · obtain ⟨live,picks,_⟩ := left
    exact (picked picks).trans (out ps)

/-- What the sections gave, one by one. -/
theorem lists {Held : Nat → bald_eh_frame_plan.Tracker → Prop} {track : Bool} {d : bald_args_diagnostics.Diagnostics} {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {p : bald_eh_frame.bald_eh_frame_policy.Policy} :
    ∀ {ss : List InputSectionId} {xs : List Parts}, List.Forall₂ (Finds (σ := σ) Held track files resolution placements p) ss xs →
    ∃ (zs : List (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey)) (ys : List (FrameOutput.Parsed σ)),
      List.Forall₂ (fun s y => parse_input (σ := σ) track d files resolution placements s p = ok (.Ok y) ∧ FrameOutput.Plain y) ss ys ∧
      ys.map FrameOutput.keys = zs.map (fun k => (FrameSection.records k.1,k.2)) ∧ List.Forall₂ FrameMany.Gives ((ss.map ident).zip xs) ((ss.map ident).zip zs) ∧
      (ys.map (·.1.val.length)).sum ≤ count xs ∧ ∀ y ∈ ys, FramePlan.Told Held y
  | _, _, .nil => ⟨[],[],.nil,rfl,.nil,Nat.le_refl _,by simp⟩
  | s :: ss, x :: xs, .cons one more => by
    obtain ⟨zs,ys,a,b,c,e,told⟩ := lists (d := d) more
    obtain ⟨obj,recs,keys,after,proof,file,run,⟨v,w⟩,gives,held⟩ := one
    have same : (FrameSection.records recs).val.length = recs.val.length := by simp [FrameSection.records]
    refine ⟨(recs,keys) :: zs,(FrameSection.records recs,keys,after,proof) :: ys,.cons ⟨?_,v,w⟩ a,by simp [FrameOutput.keys,b],.cons gives c,?_⟩
    · unfold parse_input
      simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,bind_ok,file]
      have tracked : parse_tracked (σ := σ) track files resolution placements s obj p = ok (.Ok (FrameSection.records recs,keys,after,proof)) := by
        unfold parse_tracked; cases track <;> simpa using run
      simp only [tracked,bind_ok,core.result.Result.map_err]
    · have fits : recs.val.length ≤ x.length := left_few gives.2.2
      refine ⟨by simp only [List.map_cons,List.sum_cons,count] at e ⊢; rw [same]; omega,fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun t is => ⟨_,by dsimp only; rw [same]; exact FrameMany.seen_few (ident s) gives.2.1 gives.2.2,held t is⟩
      · exact told y mem

/-- **`collect_with_policy` returns every FDE of the input sections whose code the link keeps, and no other**, in the order of the inputs. Each comes after a CIE with the
bytes and relocations of its own one, and the records lie one after another. -/
theorem any_link (linked : FrameOutput.Linked σ) (nothing : bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := σ) = ok ⟨false,false,false,false,false⟩)
    (serial : Serial σ) (parallel : Parallel σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics) (files : Slice bald_input_types.ObjectFile)
    (resolution : bald_resolve_types.Resolution) (placements : Slice (Slice bald_layout_placement.Placement)) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (ends : (p.header && !p.lld) = true → FramePlan.Ends Held)
    {sections : alloc.vec.Vec InputSectionId} (inputs : input_sections (σ := σ) par placements = ok sections)
    (there : ∀ s ∈ sections.val, FrameOutput.There (σ := σ) files s) {xs : List Parts}
    (finds : List.Forall₂ (Finds (σ := σ) Held (p.header && !p.lld) files resolution placements p) sections.val xs)
    (few : count xs < 4294967295) (room : sections.val.length < Std.Usize.max) :
    ∃ eh by_ out, collect_with_policy (σ := σ) par d files resolution placements p = ok (.Ok eh) ∧ FrameGather.Collected (σ := FrameParsed.Shipped) by_ out ∧ FrameGather.Linked out ∧
      List.Forall₂ (fun (x : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId × FrameMany.Live CieKey) i => FrameMany.Has x.1 x.2 i)
        (FrameMany.all ((sections.val.map ident).zip xs)) (FrameGather.fdes out) ∧
      (∀ e ∈ out, ∃ x ∈ (sections.val.map ident).zip xs, FrameMany.From x.1 x.2 e.1) ∧
      eh.frags.val = by_.frags.val.map frag ∧ FrameOutput.Sized (σ := σ) files sections.val by_.size eh.size ∧ (eh.table ≠ .Omit → eh.fde_count = by_.fde_count) := by
  obtain ⟨zs,ys,parsed,keys_,gives,sum,told⟩ := lists finds
  obtain ⟨header,last,begins,joins⟩ := FramePlan.planned ends ys told (by omega)
  have len : sections.val.length = zs.length := by
    have := congrArg List.length keys_
    simp only [List.length_map] at this
    rw [parsed.length_eq,this]
  have room_ : zs.length ≤ Std.Usize.max := by rw [← len]; exact sections.property
  let given : alloc.vec.Vec (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey) := .from zs room_
  let ids : Slice _root_.bald_eh_frame_collect.bald_input_types.InputSectionId := .from (sections.val.map ident) (by simp)
  let kept : alloc.vec.Vec FrameOutput.Keys := .from (zs.map fun k => (FrameSection.records k.1,k.2)) (by simpa using room_)
  have g : given.val = zs := by simp [given]
  have i : ids.val = sections.val.map ident := by simp [ids]
  have k : kept.val = zs.map fun k => (FrameSection.records k.1,k.2) := by simp [kept]
  have number : FrameGather.count zs = (ys.map (·.1.val.length)).sum := by
    have := congrArg (fun l : List FrameOutput.Keys => (l.map (·.1.val.length)).sum) keys_
    simp only [List.map_map,Function.comp_def,FrameOutput.keys] at this
    rw [this]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    simp [FrameSection.records]
  have long : ids.val.length = given.val.length := by rw [i,g,List.length_map]; exact len
  have gives : List.Forall₂ FrameMany.Gives ((sections.val.map ident).zip xs) (ids.val.zip given.val) := by rw [i,g]; exact gives
  have few_ : FrameGather.count given.val < 2^32 := by rw [g,number]; omega
  have small : FrameGather.total given.val+4 < 2^64 := by have := bytes_few given.val; omega
  have here : sections.deref.val = sections.val := by simp [alloc.vec.Vec.deref]
  have whole : given.deref.val = given.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨eh,by_,out,run,made,chain,all_,from_,a,b,c⟩ : ∃ eh by_ out, FrameOutput.collector σ par (ys.map (·.1.val.length)).sum sections.deref kept = ok (.Ok eh) ∧
      FrameGather.Collected (σ := FrameParsed.Shipped) by_ out ∧ FrameGather.Linked out ∧
      List.Forall₂ (fun (x : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId × FrameMany.Live CieKey) i => FrameMany.Has x.1 x.2 i)
        (FrameMany.all ((sections.val.map ident).zip xs)) (FrameGather.fdes out) ∧
      (∀ e ∈ out, ∃ x ∈ (sections.val.map ident).zip xs, FrameMany.From x.1 x.2 e.1) ∧ Same eh by_ := by
    unfold FrameOutput.collector
    split
    · obtain ⟨by_,out,run,made,chain,all_,from_⟩ := FrameMany.parallel (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash key_same par ids given.deref
        (by rw [whole]; exact long) _ (by rw [whole]; exact gives) (by rw [whole]; exact few_) (by rw [whole]; exact small) (by rw [whole,g,← len]; exact room)
      obtain ⟨eh,run,same⟩ := parallel par sections.deref ids kept.deref given.deref by_ (by rw [i,here])
        (by rw [whole,g,alloc.vec.Vec.deref,Slice.from_val,k]) run
      exact ⟨eh,by_,out,run,made,chain,all_,from_,same⟩
    · obtain ⟨by_,out,run,made,chain,all_,from_⟩ := FrameMany.serial (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash key_same ids given
        long _ gives few_ small
      obtain ⟨eh,run,same⟩ := serial sections.deref ids kept given by_ (by rw [i,here]) (by rw [k,g]) run
      exact ⟨eh,by_,out,run,made,chain,all_,from_,same⟩
  obtain ⟨eh',all,a',b',c'⟩ := FrameOutput.collected linked nothing par d files resolution placements p inputs there parsed begins joins (by omega)
    kept (by rw [k,keys_]) run
  exact ⟨eh',by_,out,all,made,chain,all_,from_,by rw [a',a],b ▸ b',fun h => (c' h).trans c⟩

/-- Bald reads all headers of a section that the Lean linker accepts. -/
theorem readable {c : SystemLink.Contribution} {data : Slice Std.U8} (is : c.data = LinkBytes.bytes data.val) {all : Array SystemLink.Frames.Record}
    (read : SystemLink.Frames.records c = .ok all) : ∀ r ∈ all, ¬FrameFile.Refused data r := by
  rintro r m ⟨none_,b,e,bytes,bad⟩
  have good := SystemLink.Frames.headers read r m none_
  have sizes := SystemLink.Frames.sizes read r m
  rw [is] at good sizes
  have room : r.start+r.size ≤ data.val.length := by simpa using sizes.2
  obtain ⟨x,run⟩ := CieAccepts.accepts (l := data.val) (by omega) room good
  obtain ⟨out,run',gives⟩ := CieRead.encoding_exact b 8#usize .All
  obtain rfl : core.result.Result.Err e = out := by simpa using bad.symm.trans run'
  have word : (8#usize : Std.Usize).val = 8 := by simp
  have first : CieRead.first .All = false := rfl
  rw [show r.start+r.size-r.start = r.size by omega,← bytes] at run
  rw [word,first,run] at gives
  exact gives

/-- What `FrameAny.section_exact` finds, for `any_link`, if Bald converts none of the section's pointers. -/
theorem any_finds (linked : FrameSection.Linked σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : FrameSection.Reads (σ := σ) files placements at_ obj placed data relas) (wide : obj.elf32 = false) (little : obj.big_endian = false)
    {c : SystemLink.Contribution} {rs : List bald_elf_abi.Rela} {code : Nat → Prop} {home : Nat → Nat} {there : Std.U32 → Option Bool} {fixed : Std.U32 → Bool}
    (sound : FrameAny.Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ c rs code home there fixed)
    (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16) {all : Array SystemLink.Frames.Record} (read : SystemLink.Frames.records c = .ok all)
    (subjects : ∀ r ∈ all, r.cie.isSome → (∃ x, r.subject = .ok x) ∧ code (r.start+8)) (track : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    (gnu : p.lld = false) {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (tracks : track = true → FrameSection.Tracks Held files resolution placements at_ data p relas rs)
    (stays : ∀ r ∈ all, r.cie = none → ∀ h, FrameFile.Header data p.pic r.start h → h.relative = false) :
    ∃ ps, List.Forall₂ (FrameFile.Tells data c p.pic (FrameLive.stays (FrameAny.here ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ home) there fixed
        obj.first_global.val false) (FrameAny.Is ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩)) all.toList ps ∧
      Finds (σ := σ) Held track files resolution placements p at_ ps := by
  obtain ⟨res,run,gives⟩ := FrameAny.section_exact linked reads wide little sound is small read subjects track p gnu tracks
  rcases gives with ⟨_,_,r,m,bad⟩ | ⟨recs,keys,after,proof,n,relative,rfl,⟨ps,tells,own,rfl,rfl,left⟩,rel,opq,held⟩
  · exact absurd bad (readable is read r m)
  refine ⟨ps,tells,obj,recs,keys,after,proof,reads.file,run,⟨rel.trans ?_,opq⟩,⟨rfl,own,left⟩,fun t is_ => ?_⟩
  · refine List.any_eq_false.mpr fun part m => ?_
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
    have told := (List.forall₂_iff_get.mp tells).2 i (by rw [tells.length_eq]; exact lt) lt
    have member : all.toList[i]'(by rw [tells.length_eq]; exact lt) ∈ all := Array.mem_toList_iff.mp (List.getElem_mem _)
    simp only [List.get_eq_getElem] at told
    unfold FrameFile.Tells at told
    split at told
    · rename_i none_
      obtain ⟨a,b,h,key,same,_,_,header,_⟩ := told
      rw [same]
      simpa [FrameMixed.Part.relative] using stays _ member none_ h header
    · obtain ⟨a,b,o,h,k,same,_⟩ := told
      rw [same]; simp [FrameMixed.Part.relative]
  · cases track with
    | false => cases held.symm.trans is_
    | true => obtain ⟨_,same,held⟩ := held; cases same.symm.trans is_; exact held

#print axioms any_link
#print axioms any_finds
end FrameAnyLink
