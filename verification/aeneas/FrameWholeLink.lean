import FramePlan
import FrameSerial

/-! `collect_with_policy` returns what the collector makes of the records that the reference reads. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open bald_input_types (InputSectionId)
namespace FrameWholeLink
variable {σ : Type} [Foreign σ] [Calls σ]

deriving instance DecidableEq for bald_got_key.GotTarget
deriving instance DecidableEq for InputSectionId
deriving instance DecidableEq for CieKey

theorem all_same {T : Type} [DecidableEq T] {eq : core.cmp.PartialEq T T} (h : ∀ a b, eq.eq a b = ok (decide (a = b))) :
    ∀ a b : List T, a.length = b.length → List.allM (fun (x,y) => eq.eq x y) (a.zip b) = ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, len => by
    have ih := all_same h xs ys (by simpa using len)
    simp only [List.zip_cons_cons,List.allM]
    rw [h]
    refine (bind_ok _ _).trans ?_
    by_cases e : x = y
    · subst e; simp only [decide_true,List.cons.injEq,true_and]; exact ih
    · simp only [e,decide_false,List.cons.injEq,false_and]; rfl

theorem target_same (a b : bald_got_key.GotTarget) : bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq,Discriminant.read_discriminant,
    bald_got_key.GotTarget.read_discriminant,bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,
    bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
  split <;> simp [*]

/-- Two CIEs have one key exactly if they have the same bytes and the same relocations. -/
theorem key_same (a b : CieKey) : CieKey.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  have rows : ∀ x y : Std.U64 × bald_got_key.GotTarget × Std.I64, (TupleVUT.Insts.CoreCmpPartialEqTupleVUT core.cmp.PartialEqU64
      bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget core.cmp.PartialEqI64).eq x y = ok (decide (x = y)) := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp only [core.tuple.PartialEqTriple.eq,core.tuple.PartialEqPair.eq,target_same,Prod.mk.injEq]
    by_cases h1 : a = d <;> by_cases h2 : b = e <;> simp [h1,h2]
  have bytes : (a.bytes.val.map UScalar.val == b.bytes.val.map UScalar.val) = decide (a.bytes = b.bytes) := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [beq_iff_eq,decide_eq_true_iff]
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    exact Slice.eq_iff _ _ |>.mpr (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h)
  have some_ : core.option.PartialEqOption.eq bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId a.opaque b.opaque = ok (decide (a.opaque = b.opaque)) := by
    cases a.opaque <;> cases b.opaque <;> simp [core.option.PartialEqOption.eq,bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
    rename_i x y
    obtain ⟨x1,x2⟩ := x
    obtain ⟨y1,y2⟩ := y
    simp only [bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,bind_ok,InputSectionId.mk.injEq]
    by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> simp [h1,h2]
  have relocs : alloc.vec.partial_eq.PartialEqVec.eq (TupleVUT.Insts.CoreCmpPartialEqTupleVUT core.cmp.PartialEqU64
      bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget core.cmp.PartialEqI64) a.relocs b.relocs = ok (decide (a.relocs = b.relocs)) := by
    unfold alloc.vec.partial_eq.PartialEqVec.eq
    split
    · rename_i len
      rw [all_same rows _ _ (by simpa using len)]
      exact congrArg ok (decide_eq_decide.mpr (alloc.vec.Vec.eq_iff _ _).symm)
    · rename_i len
      have : a.relocs ≠ b.relocs := fun h => len (by rw [h])
      simp [this]
  obtain ⟨a1,a2,a3⟩ := a
  obtain ⟨b1,b2,b3⟩ := b
  simp only [CieKey.Insts.CoreCmpPartialEqCieKey.eq,core.slice.cmp.PartialEqSlice.eq_u8,bytes,some_,relocs,bind_ok]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1,h2]

/-- `bald-eh-frame-collect` is translated on its own and for its caller. -/
def ident (s : InputSectionId) : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId := ⟨s.file,s.section⟩

def kind : _root_.bald_eh_frame_collect.bald_layout_script_types.FragKind → bald_layout_script_types.FragKind
  | .Cie e => .Cie e
  | .Fde c e => .Fde c e

def frag (f : _root_.bald_eh_frame_collect.bald_layout_script_types.Frag) : bald_layout_script_types.Frag :=
  ⟨⟨f.section.file,f.section.section⟩,f.in_off,f.len,f.out_off,kind f.kind⟩

/-- The records, the size and the count of FDEs are the same. -/
def Same (eh : bald_layout_script_types.EhFrames) (by_ : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := FrameParsed.Shipped)) : Prop :=
  eh.frags.val = by_.frags.val.map frag ∧ eh.size = by_.size ∧ eh.fde_count = by_.fde_count

/-- The collector for small links that `collect_with_policy` calls is the shipped one. -/
def Serial (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ (all : Slice InputSectionId) (ids : Slice _root_.bald_eh_frame_collect.bald_input_types.InputSectionId) (kept : alloc.vec.Vec FrameOutput.Keys)
    (given : alloc.vec.Vec (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey)) by_, ids.val = all.val.map ident →
    kept.val = given.val.map (fun k => (FrameSection.records k.1,k.2)) →
    _root_.bald_eh_frame_collect.collect_serial (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash ids given = ok (.Ok by_) →
    ∃ eh, bald_eh_frame.bald_eh_frame_collect.collect_serial (σ := σ) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash all kept = ok (.Ok eh) ∧ Same eh by_

/-- So is the one for large links. -/
def Parallel (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ (par : bald_par.Par) (all : Slice InputSectionId) (ids : Slice _root_.bald_eh_frame_collect.bald_input_types.InputSectionId) (kept : Slice FrameOutput.Keys)
    (given : Slice (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey)) by_, ids.val = all.val.map ident →
    kept.val = given.val.map (fun k => (FrameSection.records k.1,k.2)) →
    _root_.bald_eh_frame_collect.parallel.collect_parallel (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash par ids given = ok (.Ok by_) →
    ∃ eh, bald_eh_frame.bald_eh_frame_collect.parallel.collect_parallel (σ := σ) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash par all kept = ok (.Ok eh) ∧ Same eh by_

/-- `parse_section` found the CIE and the FDEs `x` in the section `s`. -/
def Finds (Held : Nat → bald_eh_frame_plan.Tracker → Prop) (track : Bool) (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (placements : Slice (Slice bald_layout_placement.Placement)) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (s : InputSectionId)
    (x : FrameSerial.Input CieKey) : Prop :=
  ∃ obj recs keys after proof, Slice.index_usize files (UScalar.cast .Usize s.file) = ok obj ∧
    parse_section (σ := σ) track files resolution placements s obj p = ok (.Ok (FrameSection.records recs,keys,after,proof)) ∧
    FrameSection.Clear ⟨false,false,false,false,false⟩ after ∧ FrameSerial.Gives x (ident s,recs,keys) ∧
    ∀ t, proof = some t → Held x.kept.length t

/-- The number of records that the collector gets. -/
def count (xs : List (FrameSerial.Input CieKey)) : Nat := (xs.map fun x => if x.kept = [] then 0 else x.kept.length+1).sum

theorem bytes_few : ∀ zs : List (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey), FrameGather.total zs ≤ FrameGather.count zs*2^32 := by
  have record : ∀ rs : List _root_.bald_eh_frame_collect.Rec, FrameGather.bytes rs ≤ rs.length*2^32 := by
    intro rs
    induction rs with
    | nil => simp [FrameGather.bytes]
    | cons r rs ih =>
      have : r.len.val < 2^32 := r.len.hBounds
      simp only [FrameGather.bytes,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢; omega
  intro zs
  induction zs with
  | nil => simp [FrameGather.total]
  | cons z zs ih =>
    have := record z.1.val
    simp only [FrameGather.total,FrameGather.count,List.map_cons,List.sum_cons] at ih ⊢; omega

/-- What the sections gave, one by one. -/
theorem lists {Held : Nat → bald_eh_frame_plan.Tracker → Prop} {track : Bool} {d : bald_args_diagnostics.Diagnostics} {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {p : bald_eh_frame.bald_eh_frame_policy.Policy} :
    ∀ {ss : List InputSectionId} {xs : List (FrameSerial.Input CieKey)}, List.Forall₂ (Finds (σ := σ) Held track files resolution placements p) ss xs →
    ∃ (zs : List (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey)) (ys : List (FrameOutput.Parsed σ)),
      List.Forall₂ (fun s y => parse_input (σ := σ) track d files resolution placements s p = ok (.Ok y) ∧ FrameOutput.Plain y) ss ys ∧
      ys.map FrameOutput.keys = zs.map (fun k => (FrameSection.records k.1,k.2)) ∧ List.Forall₂ FrameSerial.Gives xs ((ss.map ident).zip zs) ∧
      (ys.map (·.1.val.length)).sum = count xs ∧ ∀ y ∈ ys, FramePlan.Told Held y
  | _, _, .nil => ⟨[],[],.nil,rfl,.nil,rfl,by simp⟩
  | s :: ss, x :: xs, .cons one more => by
    obtain ⟨zs,ys,a,b,c,e,told⟩ := lists (d := d) more
    obtain ⟨obj,recs,keys,after,proof,file,run,⟨u,v,w⟩,gives,held⟩ := one
    have size : recs.val.length = if x.kept = [] then 0 else x.kept.length+1 := by
      obtain ⟨_,_,is⟩ := gives
      split at is <;> rename_i h <;> simp [h,is.1]
    have same : (FrameSection.records recs).val.length = recs.val.length := by simp [FrameSection.records]
    refine ⟨(recs,keys) :: zs,(FrameSection.records recs,keys,after,proof) :: ys,.cons ⟨?_,u,v,w⟩ a,by simp [FrameOutput.keys,b],.cons gives c,?_⟩
    · unfold parse_input
      simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,bind_ok,file]
      have tracked : parse_tracked (σ := σ) track files resolution placements s obj p = ok (.Ok (FrameSection.records recs,keys,after,proof)) := by
        unfold parse_tracked; cases track <;> simpa using run
      simp only [tracked,bind_ok,core.result.Result.map_err]
    · refine ⟨by simp only [List.map_cons,List.sum_cons,count] at e ⊢; rw [same,size,e],fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun t is => ⟨_,by dsimp only; rw [same,size]; split <;> simp_all,held t is⟩
      · exact told y mem

/-- **`collect_with_policy` returns the CIEs and the kept FDEs of all input sections**, and each FDE names an equal CIE. -/
theorem whole_link (linked : FrameOutput.Linked σ) (nothing : bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := σ) = ok ⟨false,false,false,false,false⟩)
    (serial : Serial σ) (parallel : Parallel σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics) (files : Slice bald_input_types.ObjectFile)
    (resolution : bald_resolve_types.Resolution) (placements : Slice (Slice bald_layout_placement.Placement)) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (ends : (p.header && !p.lld) = true → FramePlan.Ends Held)
    {sections : alloc.vec.Vec InputSectionId} (inputs : input_sections (σ := σ) par placements = ok sections)
    (there : ∀ s ∈ sections.val, FrameOutput.There (σ := σ) files s) {xs : List (FrameSerial.Input CieKey)}
    (finds : List.Forall₂ (Finds (σ := σ) Held (p.header && !p.lld) files resolution placements p) sections.val xs)
    (few : count xs < 4294967295) (room : sections.val.length < Std.Usize.max) :
    ∃ eh by_, collect_with_policy (σ := σ) par d files resolution placements p = ok (.Ok eh) ∧ FrameSerial.Made (σ := FrameParsed.Shipped) by_ xs ∧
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
  have number : FrameGather.count zs = count xs := by
    rw [← sum]
    have := congrArg (fun l : List FrameOutput.Keys => (l.map (·.1.val.length)).sum) keys_
    simp only [List.map_map,Function.comp_def,FrameOutput.keys] at this
    rw [this]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    simp [FrameSection.records]
  have long : ids.val.length = given.val.length := by rw [i,g,List.length_map]; exact len
  have gives : List.Forall₂ FrameSerial.Gives xs (ids.val.zip given.val) := by rw [i,g]; exact gives
  have few_ : FrameGather.count given.val < 2^32 := by rw [g,number]; omega
  have small : FrameGather.total given.val+4 < 2^64 := by have := bytes_few given.val; omega
  have here : sections.deref.val = sections.val := by simp [alloc.vec.Vec.deref]
  have whole : given.deref.val = given.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨eh,by_,run,made,a,b,c⟩ : ∃ eh by_, FrameOutput.collector σ par (ys.map (·.1.val.length)).sum sections.deref kept = ok (.Ok eh) ∧
      FrameSerial.Made (σ := FrameParsed.Shipped) by_ xs ∧ Same eh by_ := by
    unfold FrameOutput.collector
    split
    · obtain ⟨by_,run,made⟩ := FrameSerial.parallel (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash key_same par ids given.deref
        (by rw [whole]; exact long) xs (by rw [whole]; exact gives) (by rw [whole]; exact few_) (by rw [whole]; exact small) (by rw [whole,g,← len]; exact room)
      obtain ⟨eh,run,same⟩ := parallel par sections.deref ids kept.deref given.deref by_ (by rw [i,here])
        (by rw [whole,g,alloc.vec.Vec.deref,Slice.from_val,k]) run
      exact ⟨eh,by_,run,made,same⟩
    · obtain ⟨by_,run,made⟩ := FrameSerial.serial (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash key_same ids given
        long xs gives few_ small
      obtain ⟨eh,run,same⟩ := serial sections.deref ids kept given by_ (by rw [i,here]) (by rw [k,g]) run
      exact ⟨eh,by_,run,made,same⟩
  obtain ⟨eh',all,a',b',c'⟩ := FrameOutput.collected linked nothing par d files resolution placements p inputs there parsed begins joins (by rw [sum]; omega)
    kept (by rw [k,keys_]) run
  exact ⟨eh',by_,all,made,by rw [a',a],b ▸ b',fun h => (c' h).trans c⟩

open Relr.Elf.Objects (Section FileInfo) in
/-- What `parse_section` finds in a section that the reference accepts: the FDEs are those of the reference, and one stays exactly if its
function's section does. -/
theorem finds (linked : FrameSection.Linked σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : FrameSection.Reads (σ := σ) files placements at_ obj placed data relas) (wide : obj.elf32 = false) (little : obj.big_endian = false)
    {file : List Std.U8} {s : Section} {f : FileInfo} {ps : List Nat} {rs : List bald_elf_abi.Rela} {home : Nat → Nat}
    (sound : FrameSource.Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ rs home)
    (holds : EhFrame.Holds file s data) (big : s.size < 2^32-16) (dropped : Nat → Bool)
    (locals : ∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → i < obj.first_global.val ∧ FrameSource.drops placed.val (home i) = dropped sym.sect)
    (rows : List.Forall₂ (FrameParsed.Row (LinkBytes.bytes file)) (rs.map FrameSource.row) ps)
    (valid : LinkObjects.Cfi.valid (LinkBytes.bytes file) f s ps = true) (track : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (tracks : track = true → FrameSection.Tracks Held files resolution placements at_ data p relas rs) :
    ∃ is, FrameParsed.Told (LinkBytes.bytes file) f s dropped 24 ps is ∧
      Finds (σ := σ) Held track files resolution placements p at_ ⟨ident at_,⟨0#u32,27#u8,false⟩,24#usize,FrameSource.key data,is⟩ := by
  obtain ⟨recs,keys,after,proof,is,run,told,held,clear,are⟩ :=
    FrameSection.parse_exact linked reads wide little sound holds big dropped locals rows valid track p tracks
  refine ⟨is,told,obj,recs,keys,after,proof,reads.file,run,clear,⟨rfl,rfl,are⟩,fun t is_ => ?_⟩
  cases track with
  | false => cases held.symm.trans is_
  | true => obtain ⟨_,same,held⟩ := held; cases same.symm.trans is_; exact held

#print axioms finds
#print axioms whole_link
end FrameWholeLink
