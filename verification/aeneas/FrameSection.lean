import EhFrame
import FrameParsed
import FrameSource

/-! `parse_section` returns what the walk over an input section finds: its CIE and the FDEs whose functions the link keeps. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open Relr.Elf.Objects (Section FileInfo)
namespace FrameSection
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `bald-eh-frame-collect` is translated on its own and for its caller. -/
def kind : _root_.bald_eh_frame_collect.RecKind → bald_eh_frame.bald_eh_frame_collect.RecKind
  | .Fde => .Fde
  | .Cie => .Cie
  | .RelativeCie => .RelativeCie

def record (r : _root_.bald_eh_frame_collect.Rec) : bald_eh_frame.bald_eh_frame_collect.Rec := ⟨r.in_off,r.len,r.payload,r.pc_enc,kind r.kind⟩

def records (v : alloc.vec.Vec _root_.bald_eh_frame_collect.Rec) : alloc.vec.Vec bald_eh_frame.bald_eh_frame_collect.Rec :=
  .from (v.val.map record) (by simp)

def found (f : _root_.bald_eh_frame_collect.Found) : bald_eh_frame.bald_eh_frame_collect.Found := ⟨f.unsorted,f.cfi,f.relative,f.opaque,f.empty_target⟩
def given (f : bald_eh_frame.bald_eh_frame_collect.Found) : _root_.bald_eh_frame_collect.Found := ⟨f.unsorted,f.cfi,f.relative,f.opaque,f.empty_target⟩
def policy (p : bald_eh_frame.bald_eh_frame_policy.Policy) : _root_.bald_eh_frame_collect.bald_eh_frame_policy.Policy := ⟨p.lld,p.pic,p.header,p.implied⟩
def format (f : bald_eh_frame.bald_eh_frame_collect.walk.Format) : _root_.bald_eh_frame_collect.walk.Format := ⟨f.elf32,f.big_endian,f.first_global⟩
def seen (f : _root_.bald_eh_frame_collect.walk.Fde) : bald_eh_frame.bald_eh_frame_collect.walk.Fde :=
  ⟨f.pc_start,f.pc_enc,f.converted,f.pc_rela.map fun r => ⟨r.r_offset,r.r_info,r.r_addend⟩,f.first,f.last,f.extent⟩
def observer {O C : Type} (o : bald_eh_frame.bald_eh_frame_collect.walk.Observer O C) : _root_.bald_eh_frame_collect.walk.Observer O C := ⟨fun s c f => o.fde s c (seen f)⟩

def walked {K : Type} (w : _root_.bald_eh_frame_collect.walk.Walked K) : bald_eh_frame.bald_eh_frame_collect.walk.Walked K := ⟨records w.records,w.keys,w.rows⟩

def answer {K : Type} : core.result.Result (Option (_root_.bald_eh_frame_collect.walk.Walked K)) (_root_.bald_eh_frame_collect.anyhow.Error (σ := FrameParsed.Shipped)) →
    core.result.Result (Option (bald_eh_frame.bald_eh_frame_collect.walk.Walked K)) anyhow.Error
  | .Ok w => .Ok (w.map walked)
  | .Err _ => .Err ()

/-- The functions of other crates that `parse_section` calls are the shipped ones. -/
structure Linked (σ : Type) [Foreign σ] [Calls σ] : Prop where
  walk : ∀ {I C O K : Type} (i : bald_eh_frame.bald_eh_frame_collect.walk.Input I K) (w : bald_eh_frame.bald_eh_frame_collect.walk.Observer O C) (s : I) (c : C) (o : O)
    (f : bald_eh_frame.bald_eh_frame_collect.walk.Format) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (before : bald_eh_frame.bald_eh_frame_collect.Found),
    bald_eh_frame.bald_eh_frame_collect.walk.records (σ := σ) i w s c o f p before = do
      let (r,o,after) ← _root_.bald_eh_frame_collect.walk.records (σ := FrameParsed.Shipped) (FrameSource.input i) (observer w) s c o (format f) (policy p) (given before)
      ok (answer r,o,found after)
  nothing : bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := σ) = ok ⟨false,false,false,false,false⟩
  alone : ∀ f, Tuple.Insts.Bald_eh_frame_collectWalkObserverTuple.fde (σ := σ) () () f = ok ()

/-- What is asked of the plan of a GNU link's header, which Aeneas does not translate. While `parse_section` reads one section, the plan
starts, and it takes each FDE that the walk shows it. `Held n t` says what is known about the plan `t` after `n` FDEs. -/
structure Tracks (Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop) (files : Slice bald_input_types.ObjectFile)
    (resolution : bald_resolve_types.Resolution) (placements : Slice (Slice bald_layout_placement.Placement)) (at_ : bald_input_types.InputSectionId)
    (data : Slice Std.U8) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (relas : bald_reloc_records.Relocations) (rs : List bald_elf_abi.Rela) : Prop where
  fresh : ∃ t, Box.Insts.CoreDefaultDefault.default (σ := σ) bald_eh_frame_plan.Tracker.Insts.CoreDefaultDefault = ok t ∧ Held 0 t
  takes : ∀ unsorted, ∃ x, bald_eh_frame_plan.Context.new (σ := σ) files resolution placements at_ data p unsorted = ok x ∧
    ∀ n t f, n < 4294967295 → Held n t → FrameParsed.Shown (rs.map FrameSource.row) f →
      ∃ t', bald_eh_frame_plan.Tracker.Insts.Bald_eh_frame_collectWalkObserverHeaderRows.fde t ⟨x,relas⟩ (seen f) = ok t' ∧ Held (n+1) t'

/-- No relocation is left after the last. -/
theorem past {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela} (h : FrameSource.Table t rs) {n : Std.Usize} (all : n.val = rs.length) :
    ∃ r, t.slice (core.slice.index.SliceIndexRangeFromUsizeSlice bald_elf_abi.Rela)
      (core.slice.index.SliceIndexRangeFromUsizeSlice bald_reloc_records.CompactRela) ⟨n⟩ = ok r ∧ r.is_empty = ok true := by
  obtain ⟨m,len,is⟩ := h.count
  have empty {T : Type} (s : Slice T) (h : s.val.length = n.val) : (s.drop n).val = [] := by simp [h]
  cases t with
  | Full rows =>
    have same : rows.val.length = n.val := by
      simp only [bald_reloc_records.Relocations.len,ok.injEq] at len
      rw [all,← is,← len]; simp
    refine ⟨.Full (rows.drop n),?_,?_⟩
    · unfold bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
      simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,core.option.Option.map,same,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,bald_reloc_records.Relocations.Full.constructor,
        core.option.Option.expect]
    · have none_ : (rows.drop n).len = 0#usize := UScalar.eq_of_val_eq (by simp [same])
      simp only [bald_reloc_records.Relocations.is_empty,bald_reloc_records.Relocations.len,bind_ok,none_,decide_true]
  | Compact rows =>
    have same : rows.val.length = n.val := by
      simp only [bald_reloc_records.Relocations.len,ok.injEq] at len
      rw [all,← is,← len]; simp
    refine ⟨.Compact (rows.drop n),?_,?_⟩
    · unfold bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
      simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,core.option.Option.map,same,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,bald_reloc_records.Relocations.Compact.constructor,
        core.option.Option.expect]
    · have none_ : (rows.drop n).len = 0#usize := UScalar.eq_of_val_eq (by simp [same])
      simp only [bald_reloc_records.Relocations.is_empty,bald_reloc_records.Relocations.len,bind_ok,none_,decide_true]

/-- What `parse_section` reads. -/
structure Reads (files : Slice bald_input_types.ObjectFile) (placements : Slice (Slice bald_layout_placement.Placement)) (at_ : bald_input_types.InputSectionId)
    (obj : bald_input_types.ObjectFile) (placed : Slice bald_layout_placement.Placement) (data : Slice Std.U8) (relas : bald_reloc_records.Relocations) : Prop where
  file : Slice.index_usize files (UScalar.cast .Usize at_.file) = ok obj
  places : Slice.index_usize placements (UScalar.cast .Usize at_.file) = ok placed
  bytes : bald_input_types.ObjectFile.section_bytes (σ := σ) obj (UScalar.cast .Usize at_.section) = ok (.Ok data)
  table : bald_input_types.ObjectFile.relas_for (σ := σ) obj (UScalar.cast .Usize at_.section) = ok (.Ok relas)

/-- The section is in order, as it was read, and none of its pointers is converted. -/
def Clear (before after : bald_eh_frame.bald_eh_frame_collect.Found) : Prop :=
  after.unsorted = before.unsorted ∧ after.relative = before.relative ∧ after.opaque = before.opaque

/-- `parse_records`, once the walk has found the records. -/
theorem parsed (linked : Linked σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : Reads (σ := σ) files placements at_ obj placed data relas) {rs : List bald_elf_abi.Rela} (table : FrameSource.Table relas rs)
    (HEADER : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (before : bald_eh_frame.bald_eh_frame_collect.Found)
    {Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop} (tracks : HEADER = true → Tracks Held files resolution placements at_ data p relas rs)
    {P : _root_.bald_eh_frame_collect.walk.Walked CieKey → Nat → Prop}
    (walk : ∀ {O C : Type} (watch : bald_eh_frame.bald_eh_frame_collect.walk.Observer O C) (c : C) (Good : Nat → O → Prop),
      FrameParse.Takes (observer watch) c (FrameParsed.Shown (rs.map FrameSource.row)) Good → ∀ o : O, Good 0 o → ∃ w o' after n, _root_.bald_eh_frame_collect.walk.records (σ := FrameParsed.Shipped) (FrameSource.input (Source.Insts.Bald_eh_frame_collectWalkInputCieKey (σ := σ)))
        (observer watch) ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ c o ⟨obj.elf32,obj.big_endian,obj.first_global⟩ (policy p) (given before) =
          ok (.Ok (some w),o',after) ∧ FrameParse.Same (given before) after ∧ w.rows.val = rs.length ∧ Good n o' ∧ P w n) :
    ∃ w after proof n, parse_records (σ := σ) HEADER files resolution placements at_ relas p before =
      ok (.Ok (some (records w.records,w.keys,proof)),after) ∧ Clear before after ∧ P w n ∧
        (if HEADER then ∃ t, proof = some t ∧ Held n t else proof = none) := by
  have full : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice bald_layout_placement.Placement) placed () = ok placed := rfl
  cases HEADER with
  | false =>
    obtain ⟨w,o,after,n,run,clear,count,_,holds⟩ := walk (Tuple.Insts.Bald_eh_frame_collectWalkObserverTuple (σ := σ)) () (fun _ _ => True)
      (fun _ _ x _ _ _ => ⟨(),linked.alone _,trivial⟩) () trivial
    obtain ⟨rest,cut,none_⟩ := past table count
    refine ⟨w,found after,none,n,?_,clear,holds,rfl⟩
    unfold parse_records
    simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,reads.file]
    simp only [reads.places,reads.bytes,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,Bool.false_eq_true,ite_false,linked.walk,format,run,
      uncurry_apply_pair,answer,Option.map,walked,cut,none_,ite_true]
  | true =>
    obtain ⟨⟨t,fresh,new⟩,takes⟩ := tracks rfl
    obtain ⟨x,ctx,takes⟩ := takes before.unsorted
    obtain ⟨w,o,after,n,run,clear,count,held,holds⟩ := walk (bald_eh_frame_plan.Tracker.Insts.Bald_eh_frame_collectWalkObserverHeaderRows (σ := σ)) ⟨x,relas⟩
      Held takes t new
    obtain ⟨rest,cut,none_⟩ := past table count
    refine ⟨w,found after,some o,n,?_,clear,holds,o,rfl,held⟩
    unfold parse_records
    simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,reads.file]
    simp only [reads.places,reads.bytes,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,ite_true,ctx,fresh,linked.walk,format,run,
      uncurry_apply_pair,answer,Option.map,walked,cut,none_]

/-- **`parse_section` returns the CIE of a section that the reference accepts and exactly the FDEs whose functions the link keeps**, in
order, and nothing if it keeps none. -/
theorem parse_exact (linked : Linked σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : Reads (σ := σ) files placements at_ obj placed data relas) (wide : obj.elf32 = false) (little : obj.big_endian = false)
    {file : List Std.U8} {s : Section} {f : FileInfo} {ps : List Nat} {rs : List bald_elf_abi.Rela} {home : Nat → Nat}
    (sound : FrameSource.Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ rs home)
    (holds : EhFrame.Holds file s data) (big : s.size < 2^32-16) (dropped : Nat → Bool)
    (locals : ∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → i < obj.first_global.val ∧ FrameSource.drops placed.val (home i) = dropped sym.sect)
    (rows : List.Forall₂ (FrameParsed.Row (LinkBytes.bytes file)) (rs.map FrameSource.row) ps)
    (valid : LinkObjects.Cfi.valid (LinkBytes.bytes file) f s ps = true) (HEADER : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    {Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop} (tracks : HEADER = true → Tracks Held files resolution placements at_ data p relas rs) :
    ∃ recs keys after proof is, parse_section (σ := σ) HEADER files resolution placements at_ obj p = ok (.Ok (records recs,keys,after,proof)) ∧
      FrameParsed.Told (LinkBytes.bytes file) f s dropped 24 ps is ∧
      (if HEADER then ∃ t, proof = some t ∧ Held (FrameParse.kept ⟨0#u32,27#u8,false⟩ is).length t else proof = none) ∧ Clear ⟨false,false,false,false,false⟩ after ∧
      if FrameParse.kept ⟨0#u32,27#u8,false⟩ is = [] then recs.val = [] ∧ keys.val = []
      else recs.val = FrameParse.cie ⟨0#u32,27#u8,false⟩ 24#usize :: FrameParse.kept ⟨0#u32,27#u8,false⟩ is ∧ keys.val = [FrameSource.key data] := by
  have long : 24 ≤ data.val.length := FrameParsed.room holds big valid
  have asks := FrameSource.asks sound long
  have locals_ : ∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → i < obj.first_global.val ∧
      ∀ n : Std.U32, n.val = i → some (FrameSource.drops placed.val (home n.val)) = some (dropped sym.sect) := by
    intro i sym here kind_
    obtain ⟨a,b⟩ := locals i sym here kind_
    exact ⟨a,fun n is => by rw [is,b]⟩
  obtain ⟨w,after,proof,_,run,clear,⟨is,rfl,told,recs⟩,same⟩ := parsed linked reads sound.table HEADER p ⟨false,false,false,false,false⟩ tracks
    (P := fun w n => ∃ is, n = (FrameParse.kept ⟨0#u32,27#u8,false⟩ is).length ∧ FrameParsed.Told (LinkBytes.bytes file) f s dropped 24 ps is ∧
      if FrameParse.kept ⟨0#u32,27#u8,false⟩ is = [] then w.records.val = [] ∧ w.keys.val = []
      else w.records.val = FrameParse.cie ⟨0#u32,27#u8,false⟩ 24#usize :: FrameParse.kept ⟨0#u32,27#u8,false⟩ is ∧ w.keys.val = [FrameSource.key data])
    fun watch c Good seen_ o good => by
      obtain ⟨w,o',after,is,run,clear,told,count,held,recs⟩ := FrameParsed.records_exact (watch := observer watch) (ctx := c) holds big obj.first_global (policy p) asks
        dropped locals_ rows valid seen_ o good (given ⟨false,false,false,false,false⟩)
      rw [wide,little]
      exact ⟨w,o',after,_,run,clear,by simpa using count,held,is,rfl,told,recs⟩
  refine ⟨w.records,w.keys,after,proof,is,?_,told,same,clear,recs⟩
  unfold parse_section
  simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok]
  simp only [reads.table,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,linked.nothing,
    parse_section.closure.Insts.CoreOpsFunctionFnPairShared4RelocationsMut16FoundResultOptionTupleVecRecVecCieKeyOptionBoxTrackerError.call,run,uncurry_apply_pair]
#print axioms parse_exact
end FrameSection
