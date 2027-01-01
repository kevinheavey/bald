import EhFrame
import FrameParsed
import FrameSource

/-! `parse_section` returns what the walk over an input section finds: its CIE and the FDEs whose functions the link keeps. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open Relr.Elf.Objects (Section FileInfo)
namespace FrameLocal
open bald_eh_frame.bald_eh_frame_collect (Rec)
open bald_eh_frame.bald_layout_placement (Placement)

abbrev Pair := Std.U32 × Std.U32

abbrev drops := FrameSource.drops

/-- Each row ends an FDE. Its beginning is the end of the preceding record,
including a record for a dropped function. -/
inductive Spans (ps : List Placement) : Std.U32 → List Pair → List Rec → Prop
  | nil {off} : Spans ps off [] []
  | more {off target stop len : Std.U32} {xs rest} : off.val ≤ stop.val → len.val = stop.val - off.val →
      Spans ps stop xs rest → Spans ps off ((target,stop) :: xs)
        (if drops ps target.val then rest else ⟨off,len,0#u32,27#u8,.Fde⟩ :: rest)

private theorem pushed {T : Type} (v : alloc.vec.Vec T) (x : T) (room : v.val.length < 4294967295) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨w,run,is⟩

private theorem dropped (ps : Slice Placement) (target : Std.U32) :
    (do
      let i ← lift (UScalar.cast .Usize target)
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Placement) ps i
      core.option.Option.is_some_and local_records.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PlacementBool o ()) =
        ok (drops ps.val target.val) := by
  have cast : (UScalar.cast .Usize target : Std.Usize).val = target.val := by simp
  have get (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Placement) ps i = ok ps.val[i.val]? := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get]
  simp only [lift,bind_ok,get,cast,drops,FrameSource.drops]
  cases ps.val[target.val]? <;> simp only [core.option.Option.is_some_and,
    local_records.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PlacementBool.call_once,
    bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,Option.any]

theorem loop_rows (ps : Slice Placement) (s : Slice Pair) {xs : List Pair} {rs : List Rec} {off : Std.U32}
    (spans : Spans ps.val off xs rs) (i : Nat) (tail : s.val.drop i = xs) (v : alloc.vec.Vec Rec)
    (room : v.val.length + xs.length < 4294967295) :
    ∃ w, local_records_loop ⟨s,i⟩ ps v off = ok w ∧ w.val = v.val ++ rs := by
  induction spans generalizing i v with
  | nil =>
    refine ⟨v,?_,by simp⟩
    unfold local_records_loop
    apply LoopRounds.last
    simp only [local_records_loop.body,LoopRounds.noItem s i tail,bind_ok]
    rfl
  | @more off target stop len xs rest fits diff _ ih =>
    obtain ⟨next,left,_⟩ := LoopRounds.item s i _ _ tail
    have get (j : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Placement) ps j = ok ps.val[j.val]? := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get]
    have read := dropped ps target
    simp only [lift,bind_ok,get] at read
    simp only [List.length_cons] at room
    split <;> rename_i gone
    · obtain ⟨w,run,val⟩ := ih _ left v (by omega)
      refine ⟨w,?_,val⟩
      unfold local_records_loop at run ⊢
      refine Eq.trans (LoopRounds.more ?_) run
      simp only [local_records_loop.body,next,bind_ok,uncurry_apply_pair,lift,get,read]
      simp only [gone,ite_true]
    · obtain ⟨n,sub,wrap,nval⟩ := Straight.minus32 stop off fits
      have same : n = len := UScalar.eq_of_val_eq (nval.trans diff.symm)
      rw [same] at sub wrap
      obtain ⟨v',adds,more⟩ := pushed v ⟨off,len,0#u32,27#u8,.Fde⟩ (by omega)
      obtain ⟨w,run,val⟩ := ih _ left v' (by simp only [more,List.length_append,List.length_singleton]; omega)
      refine ⟨w,?_,by rw [val,more,List.append_assoc]; rfl⟩
      unfold local_records_loop at run ⊢
      refine Eq.trans (LoopRounds.more ?_) run
      simp only [local_records_loop.body,next,bind_ok,uncurry_apply_pair,lift,get,read]
      have both := And.intro sub wrap
      simp only [bind_ok,gone,Bool.false_eq_true,ite_false,both,adds]

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Materialization keeps the CIE exactly when at least one FDE survives. -/
theorem materialized (r : bald_input_types.LocalFrames) (ps : Slice Placement) (rs : List Rec)
    (nothing : bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := σ) = ok ⟨false,false,false,false,false⟩)
    (short : r.rows.val.length < 2^31) (wide : r.cie.val ≤ r.data.val.length)
    (spans : Spans ps.val r.cie r.rows.val rs) :
    ∃ (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec CieKey) (bytes : Slice Std.U8),
      local_records (σ := σ) r ps = ok (out,keys,⟨false,true,false,false,false⟩,none) ∧
      bytes.val = r.data.val.slice 0 r.cie.val ∧
      if rs = [] then out.val = [] ∧ keys.val = []
      else out.val = ⟨0#u32,r.cie,0#u32,27#u8,.Cie⟩ :: rs ∧ keys.val = [⟨bytes,none,.new _⟩] := by
  have room : (1#usize).val + (Slice.len r.rows).val ≤ Std.Usize.max := by
    rw [Slice.len_val]; scalar_tac
  obtain ⟨cap,add,wrap,_⟩ := Straight.plusSize 1#usize (Slice.len r.rows) room
  have lifted : lift (Std.Usize.wrapping_add 1#usize (Slice.len r.rows)) = ok cap := by rw [wrap]; rfl
  have both := And.intro add lifted
  obtain ⟨v,push,one⟩ := pushed (alloc.vec.Vec.with_capacity Rec cap) ⟨0#u32,r.cie,0#u32,27#u8,.Cie⟩ (by simp [alloc.vec.Vec.with_capacity])
  obtain ⟨w,run,val⟩ := loop_rows ps r.rows spans 0 (by simp) v (by simp [one,alloc.vec.Vec.with_capacity]; omega)
  rw [one] at val
  simp [alloc.vec.Vec.with_capacity] at val
  have cast : (UScalar.cast .Usize r.cie : Std.Usize).val = r.cie.val := by simp
  obtain ⟨bytes,read,content⟩ : ∃ bytes,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) r.data { «end» := UScalar.cast .Usize r.cie } = ok bytes ∧
      bytes.val = r.data.val.slice 0 r.cie.val := by
    change ∃ bytes, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := UScalar.cast .Usize r.cie } r.data = ok bytes ∧ _
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    split
    · exact ⟨_,rfl,by rw [Slice.from_val,cast]⟩
    · rename_i h; exact absurd (by rwa [cast]) h
  have size : (alloc.vec.Vec.len w).val = 1 + rs.length := by simp [val,Nat.add_comm]
  unfold local_records
  simp only [both,push,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    run,nothing]
  by_cases empty : rs = []
  · have eq : alloc.vec.Vec.len w = 1#usize := UScalar.eq_of_val_eq (by simp [size,empty])
    simp only [eq,empty,ite_true]
    exact ⟨_,_,bytes,rfl,content,rfl,rfl⟩
  · have ne : alloc.vec.Vec.len w ≠ 1#usize := fun h => empty (by have := congrArg UScalar.val h; simp [size] at this; exact this)
    simp only [lift,ne,empty,ite_false,read,bind_ok]
    exact ⟨w,_,bytes,rfl,content,val,rfl⟩

end FrameLocal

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
structure Tracks (Held : Nat → bald_eh_frame_plan.Tracker → Prop) (files : Slice bald_input_types.ObjectFile)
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
    {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (tracks : HEADER = true → Tracks Held files resolution placements at_ data p relas rs)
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

/-- The cached offsets and targets agree with the reference when both walks
use one PC relocation per record, including at the end of the section. -/
private theorem chain_rows {f : FileInfo} {s : Section} {b : ByteArray} {placed : Slice bald_layout_placement.Placement}
    {home : Nat → Nat} {dropped : Nat → Bool}
    (locals : ∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → FrameSource.drops placed.val (home i) = dropped sym.sect)
    (big : s.size < 2^32-16)
    {ps : List Nat} {is : List FrameParse.Item} {rs : List bald_elf_abi.Rela}
    {off : Nat} {start : Std.U32} {xs : List FrameLocal.Pair}
    (shape : FrameSource.Chain home s.size start.val xs rs)
    (rows : List.Forall₂ (FrameParsed.Row b) (rs.map FrameSource.row) ps)
    (valid : LinkObjects.Cfi.records b f s off ps = true)
    (told : FrameParsed.Told b f s dropped off ps is) :
    start.val = off ∧ xs.length = rs.length ∧
      FrameLocal.Spans placed.val start xs ((FrameParse.kept ⟨0#u32,27#u8,false⟩ is).map record) := by
  induction ps generalizing is rs off start xs with
  | nil =>
    have empty : rs = [] := by simpa using rows.length_eq
    simp only [FrameParsed.Told] at told
    subst is
    simp only [LinkObjects.Cfi.records,beq_iff_eq] at valid
    subst rs
    cases xs with
    | nil => exact ⟨shape.trans valid.symm,rfl,.nil⟩
    | cons => exact False.elim shape
  | cons p ps ih =>
    cases rs
    · cases rows
    rename_i r rs
    cases xs
    · exact False.elim shape
    rename_i head xs
    obtain ⟨target,stop⟩ := head
    rw [FrameSource.Chain] at shape
    obtain ⟨offset,base,chain⟩ := shape
    obtain ⟨⟨field,symbol,_⟩,rows⟩ := List.forall₂_cons.mp rows
    rw [LinkObjects.Cfi.records,Bool.and_eq_true] at valid
    obtain ⟨first,valid⟩ := valid
    simp only [LinkObjects.Cfi.record,LinkObjects.Cfi.codeRange,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.any_eq_true,Nat.sub_zero] at first
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨long_,upto⟩,_⟩,_⟩,_⟩,_⟩,atPc⟩,_⟩,sym,named,_,_,⟨⟨⟨⟨⟨⟨⟨⟨_,info⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := first
    change r.r_offset.val = _ at field
    change r.r_info.val/2^32 = _ at symbol
    have begin_ : start.val = off := by omega
    rw [FrameParsed.Told] at told
    obtain ⟨item,tail,rfl,left,right,⟨_,at_,kept⟩,rest⟩ := told
    rw [named] at at_
    cases at_
    obtain ⟨last,count,spans⟩ := ih chain rows valid rest
    have stays : item.stays = !FrameLocal.drops placed.val target.val := by
      rw [base,symbol,kept,← locals _ _ named info]
    have start_ : UScalar.cast .U32 item.start = start := UScalar.eq_of_val_eq (by
      rw [UScalar.cast_val_eq]; exact (Nat.mod_eq_of_lt (by change item.start.val < 2^32; omega)).trans (by omega))
    let len := (FrameParse.record item.start item.stop 0#u32 27#u8 .Fde).len
    have length : len.val = stop.val - start.val := by
      change (item.stop.val - item.start.val) % 2^32 = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have more := FrameLocal.Spans.more (target := target) (off := start) (by omega) length spans
    refine ⟨begin_,by simp [count],?_⟩
    cases d : FrameLocal.drops placed.val target.val <;>
      simp [FrameParse.kept,stays,d,record,kind,FrameParse.record,start_,len] at more ⊢ <;> exact more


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
    {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (tracks : HEADER = true → Tracks Held files resolution placements at_ data p relas rs) :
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
  have ordinary (miss : p.lld = true → p.header = true → HEADER = false → obj.local_frames.isSome = true →
      bald_input_types.ObjectFile.frame_run (σ := σ) obj (UScalar.cast .Usize at_.section) data relas = ok none) :
      parse_section (σ := σ) HEADER files resolution placements at_ obj p = ok (.Ok (records w.records,w.keys,after,proof)) := by
    unfold parse_section
    simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok]
    simp only [reads.table,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,linked.nothing,core.option.Option.is_some,
      parse_section.closure.Insts.CoreOpsFunctionFnPairShared4RelocationsMut16FoundResultOptionTupleVecRecVecCieKeyOptionBoxTrackerError.call,run,uncurry_apply_pair]
    split
    · split
      · split
        · rfl
        · split
          · rename_i lld yes no some_
            have off : HEADER = false := Bool.eq_false_iff.mpr no
            simp only [reads.bytes,bind_ok,miss lld yes off some_]
          · rfl
      · rfl
    · rfl
  by_cases on : p.lld = true ∧ p.header = true ∧ HEADER = false ∧ obj.local_frames.isSome = true
  case neg =>
    exact ⟨w.records,w.keys,after,proof,is,ordinary fun a b c d => (on ⟨a,b,c,d⟩).elim,told,same,clear,recs⟩
  obtain ⟨lld,yes,rfl,some_⟩ := on
  obtain ⟨opt,hit,raw⟩ := sound.cached some_ (UScalar.cast .Usize at_.section)
  change bald_input_types.ObjectFile.frame_run (σ := σ) obj (UScalar.cast .Usize at_.section) data relas = ok opt at hit
  cases opt with
  | none => exact ⟨w.records,w.keys,after,proof,is,ordinary fun _ _ _ _ => hit,told,same,clear,recs⟩
  | some r =>
    obtain ⟨data_,_,shape⟩ := raw r rfl
    change r.data = data at data_
    change FrameSource.Chain home data.val.length r.cie.val r.rows.val rs at shape
    rw [holds.length] at shape
    simp only [LinkObjects.Cfi.valid,Bool.and_eq_true] at valid
    obtain ⟨off,short,spans⟩ := chain_rows (placed := placed) (fun i s h k => (locals i s h k).2) big shape rows valid.2 told
    obtain ⟨out,keys,bytes,got,content,agree⟩ := FrameLocal.materialized r placed _ linked.nothing
      (by rw [short];exact sound.few) (by rw [data_,off];exact long) spans
    have byte_eq : bytes = (FrameSource.key data).bytes := Slice.ext _ _ (by rw [content,data_,off,FrameSource.key,Slice.from_val])
    have cie : r.cie = 24#u32 := UScalar.eq_of_val_eq off
    have eq : out = records w.records ∧ keys = w.keys := by
      refine ⟨alloc.vec.Vec.ext _ _ ?_,alloc.vec.Vec.ext _ _ ?_⟩
      all_goals
        by_cases empty : FrameParse.kept ⟨0#u32,27#u8,false⟩ is = [] <;>
          simp [empty,cie,byte_eq] at recs agree <;>
          simp [records,recs.1,recs.2,agree.1,agree.2]; first | rfl | (simp [record,FrameParse.cie,FrameParse.record,kind]; exact UScalar.eq_of_val_eq (by simp))
    refine ⟨w.records,w.keys,⟨false,true,false,false,false⟩,none,is,?_,told,rfl,⟨rfl,rfl,rfl⟩,recs⟩
    unfold parse_section
    simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok,
      reads.table,core.result.Result.Insts.CoreOpsTry.branch,lld,yes,ite_true,Bool.false_eq_true,ite_false,
      core.option.Option.is_some,some_,reads.bytes,hit,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,
      reads.places,got,eq.1,eq.2,uncurry_apply_pair]
#print axioms parse_exact
end FrameSection
