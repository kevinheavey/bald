import FrameAnyLink
import FrameTrack

/-! The hypotheses of `FrameAnyLink` can hold together. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open bald_input_types (InputSectionId)
namespace FrameWitness

/-- The crates that `bald-eh-frame` calls. What no hypothesis is about fails. -/
inductive Modeled

instance : Foreign Modeled := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def kindBack : bald_eh_frame.bald_eh_frame_collect.RecKind → _root_.bald_eh_frame_collect.RecKind
  | .Fde => .Fde
  | .Cie => .Cie
  | .RelativeCie => .RelativeCie

/-- The inverse of `FrameSection.records`. -/
def back {K : Type} (k : alloc.vec.Vec bald_eh_frame.bald_eh_frame_collect.Rec × alloc.vec.Vec K) : alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec K :=
  (.from (k.1.val.map fun r => ⟨r.in_off,r.len,r.payload,r.pc_enc,kindBack r.kind⟩) (by simp),k.2)

def idents (all : Slice InputSectionId) : Slice _root_.bald_eh_frame_collect.bald_input_types.InputSectionId :=
  .from (all.val.map FrameWholeLink.ident) (by simp)

/-- What the collector of `bald-eh-frame-collect` returns, for its caller. -/
def frames (b : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := FrameParsed.Shipped)) : bald_layout_script_types.EhFrames :=
  ⟨0#u32,3#u8,(.from (b.frags.val.map FrameWholeLink.frag) (by simp) : alloc.vec.Vec _),b.size,b.fde_count,0#u64,.new _,false,.All,none,none,.Gnu,false,false⟩

def gathered : core.result.Result (_root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := FrameParsed.Shipped)) Unit →
    core.result.Result bald_layout_script_types.EhFrames anyhow.Error
  | .Ok b => .Ok (frames b)
  | .Err _ => .Err ()

/-- The relocation of the section: at 32, `R_X86_64_PC32` against the symbol 1. -/
def row : bald_elf_abi.Rela := ⟨32#u64,0x100000002#u64,0#i64⟩

def rows : Slice bald_elf_abi.Rela := .from [row] (by scalar_tac)

instance : Calls Modeled where
  function0 := by intros; exact fail .panic
  function1 := by intros; exact fail .panic
  function2 := by intros; exact fail .panic
  function3 := by intros; exact fail .panic
  function4 := by intros; exact fail .panic
  function5 := by intros; exact fail .panic
  function6 := by intros; exact fail .panic
  function7 := by intros; exact fail .panic
  function8 := by intros; exact fail .panic
  function9 := by intros; exact fail .panic
  function10 := by intros; exact fail .panic
  function11 := by intros; exact fail .panic
  function12 := by intros; exact fail .panic
  function13 := by intros; exact fail .panic
  function14 := by intros; exact fail .panic
  function15 := by intros; exact fail .panic
  function16 := by intros; exact fail .panic
  function17 := by intros; exact fail .panic
  function18 _ _ _ _ _ _ := ok ⟨[]⟩
  function19 d := d.default
  function20 _ f _ := f
  function21 := by intros; exact fail .panic
  function22 := by intros; exact fail .panic
  function23 := by intros; exact fail .panic
  function24 := by intros; exact fail .panic
  function25 _ _ := ok ()
  function26 := by intros; exact fail .panic
  function27 := by intros; exact fail .panic
  function28 := ok ⟨false,false,false,false,false⟩
  function29 same hash all kept := do
    let r ← _root_.bald_eh_frame_collect.collect_serial (σ := FrameParsed.Shipped) same hash (idents all) (.from (kept.val.map back) (by simp))
    ok (gathered r)
  function30 same hash par all kept := do
    let r ← _root_.bald_eh_frame_collect.parallel.collect_parallel (σ := FrameParsed.Shipped) same hash par (idents all) (.from (kept.val.map back) (by simp))
    ok (gathered r)
  function31 _ _ _ := ok ()
  function32 i w s c o f p before := do
    let (r,o,after) ← _root_.bald_eh_frame_collect.walk.records (σ := FrameParsed.Shipped) (FrameSource.input i) (FrameSection.observer w) s c o (FrameSection.format f)
      (FrameSection.policy p) (FrameSection.given before)
    ok (FrameSection.answer r,o,FrameSection.found after)
  function33 := by intros; exact fail .panic
  function34 := by intros; exact fail .panic
  function35 := by intros; exact fail .panic
  function36 obj _ := ok (.Ok obj.data)
  function37 _ _ := ok (.Ok (.Full rows))
  function38 _ parts := if h : (parts.val.map (·.val)).flatten.length ≤ Std.Usize.max then ok (.from _ h) else fail .panic
  function39 _ _ _ := ok ()
  function40 := by intros; exact fail .panic
  function41 := by intros; exact fail .panic
  function42 := by intros; exact fail .panic

/-- These crates are the shipped ones, as the theorems ask. -/
theorem section_linked : FrameSection.Linked Modeled := ⟨fun _ _ _ _ _ _ _ _ => rfl,rfl,fun _ => rfl⟩

theorem output_linked : FrameOutput.Linked Modeled :=
  ⟨fun _ parts h => ⟨.from _ h,dite_eq_left h,by simp⟩,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem back_records {K : Type} (k : alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec K) : back (FrameSection.records k.1,k.2) = k := by
  refine Prod.ext ((alloc.vec.Vec.eq_iff _ _).mpr ?_) rfl
  simp only [back,FrameSection.records,alloc.vec.Vec.from_val,List.map_map]
  refine (List.map_congr_left fun r _ => ?_).trans (List.map_id _)
  obtain ⟨_,_,_,_,k⟩ := r
  cases k <;> rfl

theorem serial : FrameWholeLink.Serial Modeled := by
  intro all ids kept given by_ is same run
  have one : idents all = ids := (Slice.eq_iff _ _).mpr (by simp [idents,is])
  have two : (alloc.vec.Vec.from (kept.val.map back) (by simp) : alloc.vec.Vec (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey)) = given :=
    (alloc.vec.Vec.eq_iff _ _).mpr (by simp [same,Function.comp_def,back_records])
  refine ⟨frames by_,?_,by simp [frames],rfl,rfl⟩
  · change (do let r ← _root_.bald_eh_frame_collect.collect_serial (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash (idents all) _; ok (gathered r)) = _
    simp only [one,two,run,bind_tc_ok,gathered]

theorem parallel : FrameWholeLink.Parallel Modeled := by
  intro par all ids kept given by_ is same run
  have one : idents all = ids := (Slice.eq_iff _ _).mpr (by simp [idents,is])
  have two : (Slice.from (kept.val.map back) (by simp) : Slice (alloc.vec.Vec _root_.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey)) = given :=
    (Slice.eq_iff _ _).mpr (by simp [same,Function.comp_def,back_records])
  refine ⟨frames by_,?_,by simp [frames],rfl,rfl⟩
  · change (do let r ← _root_.bald_eh_frame_collect.parallel.collect_parallel (σ := FrameParsed.Shipped) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash par (idents all) _; ok (gathered r)) = _
    simp only [one,two,run,bind_tc_ok,gathered]

theorem collects : FramePlan.Collects Modeled := fun _ _ _ _ => ⟨⟨[]⟩,rfl⟩

theorem boxes : FrameTrack.Boxes Modeled := ⟨fun _ => rfl,fun _ => rfl⟩

/-- The section that a compiler writes for one function: a header with `zR` and one frame description. -/
def data : Slice Std.U8 := .from
  [0x14#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0x7a#u8,0x52#u8,0#u8,1#u8,0x78#u8,0x10#u8,1#u8,0x1b#u8,0x0c#u8,7#u8,8#u8,0x90#u8,1#u8,0#u8,0#u8,
   0x14#u8,0#u8,0#u8,0#u8,0x1c#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0x10#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)

/-- The same for the Lean linker. -/
def reads : SystemLink.Contribution := ⟨2,".eh_frame",1,2,8,48,0,0,LinkBytes.bytes data.val,#[{offset := 32, code := 2, symbol := 1, addend := 0}]⟩

def found : Array SystemLink.Frames.Record := match SystemLink.Frames.records reads with
  | .ok all => all
  | .error _ => #[]

theorem records : SystemLink.Frames.records reads = .ok found := by
  have ok_ : (match SystemLink.Frames.records reads with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold found
  split at ok_
  · rename_i is; rw [is]
  · cases ok_

theorem found_is : found.map (fun r => (r.start,r.size,r.cie,r.relocs.toList.map (·.offset))) = #[(0,24,none,[]),(24,24,some 0,[32])] := by decide +kernel


/-- The file: its section 1 has the code, with the section symbol 1, and its section 2 is `.eh_frame`. -/
def object : bald_input_types.ObjectFile :=
  let head : bald_elf_abi.Shdr := ⟨0#u32,1#u32,6#u64,0#u64,64#u64,48#u64,0#u32,0#u32,8#u64,0#u64⟩
  let words : Slice Std.U32 := .from [] (by simp)
  { «name» := toStr "a.o", cache_record := none, data := data, e_machine := 62#u16, elf32 := false, big_endian := false, e_flags := 0#u32, origin := (),
    name_flags := (), section_features := (), common_storage := none, has_deplibs := false, attributes_section := none,
    sections := .from [head,head,head] (by scalar_tac), shstrtab := .from [] (by simp),
    symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩] (by scalar_tac), strtab := .from [] (by simp), shndx_ext := words,
    first_global := 2#usize, relas := (), lazy_relas := .from [] (by simp), storage := (), alloc_rela_count := 1#usize, comdat_groups := .from [] (by simp),
    comdat_order := .from [] (by simp), comdat_offsets := Array.repeat 17#usize 0#u32, comdat_bytes := words, gsym_meta := .from [] (by simp),
    sec_name_lens := .from [] (by simp), sec_class := .from [] (by simp), copied_bytes := 0#u64, section_sizes := (), merge_bytes := 0#u64,
    versioned_globals := false, symbol_features := (), has_merge_symbol := false, may_have_link_order := false, unknown_alloc_type := false,
    nonalloc_relocations := false, link_order_sections := words, version_codes := words, place_hints := words, decompressed := none }

/-- No symbol is global. -/
def names : bald_resolve_types.Resolution :=
  { lld_symbol_ranks := .new _, lazy_definitions := .new _, lazy_default_versions := .new _, name_hash_keys := (), globals := .new _, values := .new _,
    file_globals := .new _, shards := ⟨.new _,none⟩, start_stop_defined := .new _, start_stop_renamed := .new _, linker_aliases := .new _, defsym_aliases := .new _,
    has_common := false, mixed_tls := false, undefined := .new _, undefined_tail := 0#usize, positional_history := .new _, strong_dynamic_references := .new _,
    absolute_assigned := .new _, fixed_assigned := .new _, moving_absolute_assigned := .new _, script_symbols := .new _, dso_name_globals := .new _,
    rejected_symbols := .new _, active_script_provides := .Resolved, script_locals := ⟨[]⟩, inherited_version_nodes := none, original_script_defs := ⟨[]⟩,
    discarded_dynamic_sizes := ⟨[]⟩, excluded_visibility := none, gc_parents := none, gc_dead_globals := .new _, undefined_assigned := .new _,
    script_sections := none, cross_ref_sections := none, debug_unwraps := .new _ }

def files : Slice bald_input_types.ObjectFile := .from [object] (by scalar_tac)

/-- The link puts the code into its first output section, which Bald stores as the complement of 0. -/
def placed : Slice bald_layout_placement.Placement :=
  .from [⟨0#u32,0#u64⟩,⟨0xffffffff#u32,0#u64⟩,⟨bald_layout_placement.EH_FRAME_SEC,0#u64⟩] (by scalar_tac)

def placements : Slice (Slice bald_layout_placement.Placement) := .from [placed] (by scalar_tac)

/-- GNU mode with a search table, for an output with a fixed address. -/
def gnu : bald_eh_frame.bald_eh_frame_policy.Policy := ⟨false,false,true,false⟩

def at_ : InputSectionId := ⟨0#u32,2#u32⟩

theorem read : FrameSection.Reads (σ := Modeled) files placements at_ object placed data (.Full rows) := ⟨by simp [files,at_,Slice.index_usize],by simp [placements,at_,Slice.index_usize],rfl,rfl⟩

theorem symbol : (row.r_info.val/2^32,row.r_info.val%2^32,row.r_offset.val) = (1,2,32) := by decide

theorem numbers : row.r_info.val/2^32 = 1 ∧ row.r_info.val%2^32 = 2 ∧ row.r_offset.val = 32 := ⟨by decide,by decide,rfl⟩

theorem named : FrameSource.In object 1 1 := ⟨_,rfl,.inl ⟨by decide,by decide,rfl⟩⟩

theorem table : FrameSource.Table (.Full rows) [row] := FrameSource.full_table rows

theorem sound : FrameAny.Sound (σ := Modeled) ⟨files,names,placements,at_.file,object,placed,data,.Full rows⟩ reads [row] (· = 32) (fun _ => 1) (fun _ => none) (fun _ => false) := by
  obtain ⟨n1,n2,n3⟩ := numbers
  refine ⟨table,by decide,?_,?_,?_,?_,?_⟩
  · exact .cons ⟨n3.symm,n1.symm,by change row.r_info.val%2^32 ≠ 0; omega,by change 2 = row.r_info.val%2^32; omega,by decide⟩ .nil
  · intro r m; cases List.mem_singleton.mp m; rw [n3]; scalar_tac
  · intro r m; cases List.mem_singleton.mp m
    intro n is
    rw [n1] at is
    obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq is
    have few : ¬ (UScalar.cast .Usize 1#u32 : Std.Usize) ≥ Slice.len object.symbols := by simp [object]
    have own : ¬ (UScalar.cast .Usize 1#u32 : Std.Usize) ≥ object.first_global := by simp [object]
    have rest : ∃ t, (do
        let si ← bald_input_types.SymbolId.from_u32 1#u32
        let gt ← bald_got_key.GotTarget.local at_.file si
        ok (.Ok gt)) = (ok (.Ok t) : Result (core.result.Result bald_got_key.GotTarget anyhow.Error)) := by
      simp only [bald_input_types.SymbolId.from_u32,bald_got_key.GotTarget.local,bind_ok]
      exact ⟨_,rfl⟩
    obtain ⟨t,rest⟩ := rest
    unfold resolve_target
    exact ⟨t,(bind_ok _ _).trans ((ite_eq_right few).trans ((ite_eq_right own).trans rest))⟩
  · intro r m _ _; cases List.mem_singleton.mp m; rw [n1]; exact ⟨named,by decide⟩
  · intro r m _ n is far; cases List.mem_singleton.mp m; rw [n1] at is; rw [is] at far; exact absurd far (by decide)

theorem tracked : FrameSection.Tracks (σ := Modeled) FrameTrack.Counts files names placements at_ data gnu (.Full rows) [row] := by
  obtain ⟨n1,_,_⟩ := numbers
  refine FrameTrack.tracks boxes collects (home := fun _ => 1) read ⟨table,by decide,?_⟩ rfl ?_ (by simp [object,placed])
  · intro r m; cases List.mem_singleton.mp m; rw [n1]; exact ⟨named,by decide⟩
  · intro r m; cases List.mem_singleton.mp m; rw [n1]; decide

/-- The unwind sections of the link. -/
theorem inputs (par : bald_par.Par) : ∃ sections : alloc.vec.Vec InputSectionId, input_sections (σ := Modeled) par placements = ok sections ∧ sections.val = [at_] := by
  have places_ : FrameOutput.places placements.val = [(0,2)] := by decide +kernel
  obtain ⟨sections,run,is⟩ := FrameOutput.inputs output_linked par placements (by simp [placements]) (by simp [placements,placed]) (by rw [places_]; scalar_tac)
  rw [places_] at is
  refine ⟨sections,run,?_⟩
  obtain ⟨x,xs,h⟩ : ∃ x xs, sections.val = x :: xs := by cases h : sections.val with | nil => simp [h] at is | cons x xs => exact ⟨x,xs,rfl⟩
  rw [h] at is ⊢
  simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff,FrameOutput.place,Prod.mk.injEq] at is
  obtain ⟨⟨a,b⟩,rfl⟩ := is
  obtain ⟨f,s⟩ := x
  obtain rfl : f = 0#u32 := UScalar.eq_of_val_eq a
  obtain rfl : s = 2#u32 := UScalar.eq_of_val_eq b
  rfl

/-- What the walk finds in the section. -/
theorem walked : ∃ ps, List.Forall₂ (FrameFile.Tells data reads gnu.pic (FrameLive.stays (FrameAny.here ⟨files,names,placements,at_.file,object,placed,data,.Full rows⟩ fun _ => 1)
      (fun _ => none) (fun _ => false) object.first_global.val false) (FrameAny.Is ⟨files,names,placements,at_.file,object,placed,data,.Full rows⟩)) found.toList ps ∧
    FrameAnyLink.Finds (σ := Modeled) FrameTrack.Counts true files names placements gnu at_ ps := by
  have subjects : ∀ r ∈ found, r.cie.isSome → (∃ x, r.subject = .ok x) ∧ r.start+8 = 32 := by
    have all : (found.toList.all fun r => !r.cie.isSome || (match r.subject with | .ok _ => true | .error _ => false) && r.start+8 == 32) = true := by decide +kernel
    intro r m some_
    have := List.all_eq_true.mp all r (Array.mem_toList_iff.mpr m)
    simp only [some_,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at this
    refine ⟨?_,this.2⟩
    cases h : r.subject with
    | ok x => exact ⟨x,rfl⟩
    | error _ => simp [h] at this
  have stays : ∀ r ∈ found, r.cie = none → ∀ h, FrameFile.Header data gnu.pic r.start h → h.relative = false := by
    rintro r _ _ h ⟨_,raw,_,_,_,is⟩
    exact congrArg Prod.snd is
  exact FrameAnyLink.any_finds section_linked read rfl rfl sound rfl (by simp [data]) records subjects true gnu rfl (fun _ => tracked) stays

/-- **All hypotheses of `any_link` hold for this link**, those about the other crates included. Its one input section has a header and a frame description. -/
theorem witness (par : bald_par.Par) : ∃ (sections : alloc.vec.Vec InputSectionId) (xs : List FrameAnyLink.Parts) (eh : bald_layout_script_types.EhFrames),
    sections.val = [at_] ∧ List.Forall₂ (FrameAnyLink.Finds (σ := Modeled) FrameTrack.Counts true files names placements gnu) sections.val xs ∧
    collect_with_policy (σ := Modeled) par () files names placements gnu = ok (.Ok eh) := by
  obtain ⟨sections,inputs,one⟩ := inputs par
  obtain ⟨ps,tells,finds⟩ := walked
  have all : List.Forall₂ (FrameAnyLink.Finds (σ := Modeled) FrameTrack.Counts true files names placements gnu) sections.val [ps] := by
    rw [one]; exact .cons finds .nil
  have there : ∀ s ∈ sections.val, FrameOutput.There (σ := Modeled) files s := by
    rw [one]
    intro s m
    cases List.mem_singleton.mp m
    exact ⟨object,object.sections.val[2]'(by decide),data,read.file,by simp [object,at_,Slice.index_usize],rfl⟩
  have few : FrameAnyLink.count [ps] < 4294967295 := by
    have two : found.toList.length = 2 := by decide +kernel
    have := tells.length_eq
    simp only [FrameAnyLink.count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  obtain ⟨eh,_,_,run,_⟩ := FrameAnyLink.any_link output_linked rfl serial parallel par () files names placements gnu (fun _ => FrameTrack.ends boxes collects) inputs
    there all few (by rw [one]; scalar_tac)
  exact ⟨sections,_,eh,one,all,run⟩

#print axioms witness
#print axioms sound
#print axioms tracked
#print axioms records
#print axioms serial
#print axioms parallel
end FrameWitness
