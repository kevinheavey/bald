import FrameFile
import FrameKeys
import FrameSection

/-! `parse_section` for an input section with any CIEs and any relocations, in GNU mode: `FrameSection` without the form of the CIE. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open SystemLink (Contribution)
open SystemLink.Frames (Record)
open FrameSection (Linked Tracks records found given policy observer seen)
namespace FrameAny
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What `Source` finds in the file `s.obj`, whose unwind section the Lean linker reads as `c`. `code` has the offsets where a frame description
stores the address of its code. A local symbol there is in the section `home`. The answers for a global one are `there` and `fixed`. -/
structure Sound (s : Source (σ := σ)) (c : Contribution) (rs : List bald_elf_abi.Rela) (code : Nat → Prop) (home : Nat → Nat)
    (there : Std.U32 → Option Bool) (fixed : Std.U32 → Bool) : Prop where
  table : FrameSource.Table s.relas rs
  few : rs.length < 2^31
  names : List.Forall₂ FrameFile.Names c.relocs.toList (rs.map FrameSource.row)
  fits : ∀ r ∈ rs, r.r_offset.val ≤ Std.Usize.max
  resolves : ∀ r ∈ rs, FrameKeys.Resolves s r
  own : ∀ r ∈ rs, code r.r_offset.val → r.r_info.val/2^32 < s.obj.first_global.val →
    FrameSource.In s.obj (r.r_info.val/2^32) (home (r.r_info.val/2^32)) ∧ home (r.r_info.val/2^32) < s.obj.sections.val.length
  others : ∀ r ∈ rs, code r.r_offset.val → ∀ n : Std.U32, n.val = r.r_info.val/2^32 → s.obj.first_global.val ≤ n.val →
    Source.Insts.Bald_eh_frame_runsLiveTargets.global s n = ok (there n) ∧ Source.Insts.Bald_eh_frame_runsLiveTargets.absolute s n = ok (fixed n)

/-- The link keeps the section of this symbol. -/
def here (s : Source (σ := σ)) (home : Nat → Nat) (n : Std.U32) : Option Bool := some (FrameSource.drops s.file_placements.val (home n.val))

/-- The rows of the walk are those of the table. -/
def Is (s : Source (σ := σ)) (a b : Nat) (rs : List _root_.bald_eh_frame_collect.bald_elf_abi.Rela) (k : CieKey) : Prop :=
  ∃ own, rs = own.map FrameSource.row ∧ FrameKeys.Keys s a b own k

theorem asks {s : Source (σ := σ)} {c : Contribution} {rs : List bald_elf_abi.Rela} {code : Nat → Prop} {home : Nat → Nat}
    {there : Std.U32 → Option Bool} {fixed : Std.U32 → Bool} (sound : Sound s c rs code home there fixed) (small : s.data.val.length < 2^32-16) :
    FrameFile.Asks (FrameSource.input Source.Insts.Bald_eh_frame_collectWalkInputCieKey) s s.data c (rs.map FrameSource.row)
      (here s home) there fixed s.obj.first_global code (Is s) where
  bytes := rfl
  rows := FrameSource.offsets sound.table
  rela := FrameSource.rows sound.table
  names := sound.names
  fits := by
    intro r m
    obtain ⟨own,member,rfl⟩ := List.mem_map.mp m
    exact sound.fits own member
  prefetch := by
    intro i le
    exact FrameSource.fetches sound.table sound.few i (by simpa using le)
  key := by
    intro a b x y order upto rows rows' all
    have cut : FrameSizes.between (rs.map FrameSource.row) x.val y.val = ((rs.drop x.val).take (y.val-x.val)).map FrameSource.row := by
      simp [FrameSizes.between,List.map_take,List.map_drop]
    rw [cut] at all ⊢
    obtain ⟨k,run,keys⟩ := FrameKeys.key_exact (s := s) sound.table sound.few order upto rows (by simpa using rows') fun r m => by
      have := all _ (List.mem_map_of_mem m)
      have at_ : (FrameSource.row r).r_offset = r.r_offset := rfl
      rw [at_] at this
      exact ⟨this.1,by omega,sound.resolves r (List.mem_of_mem_drop (List.mem_of_mem_take m))⟩
    refine ⟨k,?_,_,rfl,keys⟩
    change (do let k ← Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key s a b x y; ok (FrameSource.answer k)) = _
    rw [run,bind_tc_ok]; rfl
  empty := by
    intro r m coded n is low
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
    have is : n.val = r.r_info.val/2^32 := is
    obtain ⟨at_,room⟩ := sound.own r member coded (by rw [← is]; exact low)
    rw [← is] at at_ room
    exact FrameSource.empties at_ room
  symbols := by
    intro r m coded n is
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
    have is : n.val = r.r_info.val/2^32 := is
    refine ⟨fun low => ?_,fun high => sound.others r member coded n is high⟩
    obtain ⟨at_,_⟩ := sound.own r member coded (by rw [← is]; exact low)
    rw [← is] at at_
    exact FrameSource.owns at_

/-- What is behind the last record can be asked for. -/
theorem behind {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela} (h : FrameSource.Table t rs) {n : Std.Usize} (upto : n.val ≤ rs.length) :
    ∃ r b, t.slice (core.slice.index.SliceIndexRangeFromUsizeSlice bald_elf_abi.Rela)
      (core.slice.index.SliceIndexRangeFromUsizeSlice bald_reloc_records.CompactRela) ⟨n⟩ = ok r ∧ r.is_empty = ok b := by
  obtain ⟨m,len,is⟩ := h.count
  cases t with
  | Full rows =>
    have long : n.val ≤ rows.val.length := by
      simp only [bald_reloc_records.Relocations.len,ok.injEq] at len
      rw [← is,← len] at upto; simpa using upto
    obtain ⟨b,empty⟩ : ∃ b, (bald_reloc_records.Relocations.Full (rows.drop n)).is_empty = ok b := by
      simp only [bald_reloc_records.Relocations.is_empty,bald_reloc_records.Relocations.len,bind_ok]; exact ⟨_,rfl⟩
    refine ⟨.Full (rows.drop n),b,?_,empty⟩
    unfold bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,core.option.Option.map,long,
      P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,bald_reloc_records.Relocations.Full.constructor,
      core.option.Option.expect]
  | Compact rows =>
    have long : n.val ≤ rows.val.length := by
      simp only [bald_reloc_records.Relocations.len,ok.injEq] at len
      rw [← is,← len] at upto; simpa using upto
    obtain ⟨b,empty⟩ : ∃ b, (bald_reloc_records.Relocations.Compact (rows.drop n)).is_empty = ok b := by
      simp only [bald_reloc_records.Relocations.is_empty,bald_reloc_records.Relocations.len,bind_ok]; exact ⟨_,rfl⟩
    refine ⟨.Compact (rows.drop n),b,?_,empty⟩
    unfold bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,core.option.Option.map,long,
      P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,bald_reloc_records.Relocations.Compact.constructor,
      core.option.Option.expect]

/-- `parse_records` in GNU mode returns what the walk returns: an error, or the records `w`. If relocations follow the records, it also marks the
section, for the warning. -/
theorem parsed (linked : Linked σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : FrameSection.Reads (σ := σ) files placements at_ obj placed data relas) {rs : List bald_elf_abi.Rela} (table : FrameSource.Table relas rs)
    (HEADER : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (gnu : p.lld = false) (before : bald_eh_frame.bald_eh_frame_collect.Found)
    {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (tracks : HEADER = true → Tracks Held files resolution placements at_ data p relas rs)
    {P : _root_.bald_eh_frame_collect.walk.Walked CieKey → _root_.bald_eh_frame_collect.Found → Nat → Prop} {Bad : Prop}
    (walk : ∀ {O C : Type} (watch : bald_eh_frame.bald_eh_frame_collect.walk.Observer O C) (c : C) (Good : Nat → O → Prop),
      FrameParse.Takes (observer watch) c (FrameParsed.Shown (rs.map FrameSource.row)) Good → ∀ o : O, Good 0 o → ∃ res o' after,
        _root_.bald_eh_frame_collect.walk.records (σ := FrameParsed.Shipped) (FrameSource.input (Source.Insts.Bald_eh_frame_collectWalkInputCieKey (σ := σ)))
          (observer watch) ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ c o ⟨obj.elf32,obj.big_endian,obj.first_global⟩ (policy p) (given before) =
            ok (res,o',after) ∧ ((∃ err, res = .Err err ∧ Bad) ∨ ∃ w n, res = .Ok (some w) ∧ w.rows.val ≤ rs.length ∧ Good n o' ∧ P w after n)) :
    ∃ res out after, parse_records (σ := σ) HEADER files resolution placements at_ relas p before = ok (res,out) ∧
      out.relative = after.relative ∧ out.opaque = after.opaque ∧
      ((∃ err, res = .Err err ∧ Bad) ∨ ∃ w proof n, res = .Ok (some (records w.records,w.keys,proof)) ∧ P w after n ∧
        if HEADER then ∃ t, proof = some t ∧ Held n t else proof = none) := by
  have full : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice bald_layout_placement.Placement) placed () = ok placed := rfl
  cases HEADER with
  | false =>
    obtain ⟨res,o,after,run,gives⟩ := walk (Tuple.Insts.Bald_eh_frame_collectWalkObserverTuple (σ := σ)) () (fun _ _ => True)
      (fun _ _ x _ _ _ => ⟨(),linked.alone _,trivial⟩) () trivial
    rcases gives with ⟨err,rfl,bad⟩ | ⟨w,n,rfl,count,_,holds⟩
    · refine ⟨.Err (core.convert.FromSame.from ()),found after,after,?_,rfl,rfl,.inl ⟨_,rfl,bad⟩⟩
      unfold parse_records
      simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,reads.file]
      simp only [reads.places,reads.bytes,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,Bool.false_eq_true,ite_false,linked.walk,FrameSection.format,run,
        uncurry_apply_pair,FrameSection.answer,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok]
    · obtain ⟨rest,b,cut,empty⟩ := behind table count
      refine ⟨_,if b then found after else {found after with unsorted := true},after,?_,by cases b <;> rfl,by cases b <;> rfl,.inr ⟨w,none,n,rfl,holds,rfl⟩⟩
      unfold parse_records
      simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,reads.file]
      simp only [reads.places,reads.bytes,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,Bool.false_eq_true,ite_false,linked.walk,FrameSection.format,run,
        uncurry_apply_pair,FrameSection.answer,Option.map,FrameSection.walked,cut,empty,gnu]
      cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  | true =>
    obtain ⟨⟨t,fresh,new⟩,takes⟩ := tracks rfl
    obtain ⟨x,ctx,takes⟩ := takes before.unsorted
    obtain ⟨res,o,after,run,gives⟩ := walk (bald_eh_frame_plan.Tracker.Insts.Bald_eh_frame_collectWalkObserverHeaderRows (σ := σ)) ⟨x,relas⟩ Held takes t new
    rcases gives with ⟨err,rfl,bad⟩ | ⟨w,n,rfl,count,held,holds⟩
    · refine ⟨.Err (core.convert.FromSame.from ()),found after,after,?_,rfl,rfl,.inl ⟨_,rfl,bad⟩⟩
      unfold parse_records
      simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,reads.file]
      simp only [reads.places,reads.bytes,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,ite_true,ctx,fresh,linked.walk,FrameSection.format,run,
        uncurry_apply_pair,FrameSection.answer,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok]
    · obtain ⟨rest,b,cut,empty⟩ := behind table count
      refine ⟨_,if b then found after else {found after with unsorted := true},after,?_,by cases b <;> rfl,by cases b <;> rfl,.inr ⟨w,some o,n,rfl,holds,o,rfl,held⟩⟩
      unfold parse_records
      simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,reads.file]
      simp only [reads.places,reads.bytes,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,ite_true,ctx,fresh,linked.walk,FrameSection.format,run,
        uncurry_apply_pair,FrameSection.answer,Option.map,FrameSection.walked,cut,empty,gnu]
      cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false]

/-- What the collector has of an input section whose records are `rs`. `Tells` says for each record what became of it, and `Left` what goes
when no frame description needs it. -/
def Has (s : Source (σ := σ)) (c : Contribution) (pic : Bool) (keeps : Std.U32 → Bool) (rs : List Record)
    (recs : List _root_.bald_eh_frame_collect.Rec) (keys : List CieKey) (seen : Nat) (relative : Bool) : Prop :=
  ∃ ps : List (FrameMixed.Part CieKey), List.Forall₂ (FrameFile.Tells s.data c pic keeps (Is s)) rs ps ∧ FrameMixed.Owned [] ps ∧ seen = (ps.map FrameMixed.Part.seen).sum ∧
    relative = ps.any FrameMixed.Part.relative ∧ FrameMixed.Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) recs keys

/-- **`parse_section` returns the records that the Lean linker reads in the section**, without the frame descriptions of code that the link drops, or
it cannot read one of the headers. This is GNU mode. -/
theorem section_exact (linked : Linked σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : FrameSection.Reads (σ := σ) files placements at_ obj placed data relas) (wide : obj.elf32 = false) (little : obj.big_endian = false)
    {c : Contribution} {rs : List bald_elf_abi.Rela} {code : Nat → Prop} {home : Nat → Nat} {there : Std.U32 → Option Bool} {fixed : Std.U32 → Bool}
    (sound : Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ c rs code home there fixed)
    (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16) {all : Array Record} (read : SystemLink.Frames.records c = .ok all)
    (subjects : ∀ r ∈ all, r.cie.isSome → (∃ x, r.subject = .ok x) ∧ code (r.start+8)) (HEADER : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    (gnu : p.lld = false) {Held : Nat → bald_eh_frame_plan.Tracker → Prop} (tracks : HEADER = true → Tracks Held files resolution placements at_ data p relas rs) :
    ∃ res, parse_section (σ := σ) HEADER files resolution placements at_ obj p = ok res ∧
      ((∃ err, res = .Err err ∧ ∃ r ∈ all, FrameFile.Refused data r) ∨ ∃ recs keys after proof n relative, res = .Ok (records recs,keys,after,proof) ∧
        Has ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ c p.pic
          (FrameLive.stays (here ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ home) there fixed obj.first_global.val false) all.toList recs.val keys.val n relative ∧
        after.relative = relative ∧ after.opaque = false ∧ if HEADER then ∃ t, proof = some t ∧ Held n t else proof = none) := by
  have answers := asks sound small
  obtain ⟨res,out,after,run,rel,opq,gives⟩ := parsed linked reads sound.table HEADER p gnu ⟨false,false,false,false,false⟩ tracks
    (P := fun w after n => ∃ relative, Has ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ c p.pic
      (FrameLive.stays (here ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ home) there fixed obj.first_global.val false) all.toList w.records.val w.keys.val n relative ∧
      after.relative = relative ∧ after.opaque = false) (Bad := ∃ r ∈ all, FrameFile.Refused data r)
    fun watch c Good seen_ o good => by
      obtain ⟨res,o',after,run,gives⟩ := FrameFile.collects (watch := observer watch) (ctx := c) (p := policy p) gnu is small answers read subjects seen_ o good
        (given ⟨false,false,false,false,false⟩)
      rw [wide,little]
      refine ⟨res,o',after,run,gives.imp id ?_⟩
      rintro ⟨w,ps,rfl,tells,own,rows,marks,held,left⟩
      refine ⟨w,_,rfl,by simpa using rows,held,_,⟨ps,?_,own,rfl,rfl,left⟩,by simpa [given] using marks.2.1,marks.2.2⟩
      have lld : (policy p).lld = false := gnu
      rw [lld] at tells
      exact tells
  rcases gives with ⟨err,rfl,bad⟩ | ⟨w,proof,n,rfl,⟨relative,has,a,b⟩,same⟩
  · refine ⟨.Err (core.convert.FromSame.from err),?_,.inl ⟨_,rfl,bad⟩⟩
    unfold parse_section
    simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok]
    simp only [gnu,Bool.false_eq_true,ite_false,reads.table,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,linked.nothing,
      parse_section.closure.Insts.CoreOpsFunctionFnPairShared4RelocationsMut16FoundResultOptionTupleVecRecVecCieKeyOptionBoxTrackerError.call,run,uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok]
  · refine ⟨_,?_,.inr ⟨w.records,w.keys,out,proof,n,relative,rfl,has,rel.trans a,opq.trans b,same⟩⟩
    unfold parse_section
    simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok]
    simp only [gnu,Bool.false_eq_true,ite_false,reads.table,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,linked.nothing,
      parse_section.closure.Insts.CoreOpsFunctionFnPairShared4RelocationsMut16FoundResultOptionTupleVecRecVecCieKeyOptionBoxTrackerError.call,run,uncurry_apply_pair]

#print axioms section_exact
end FrameAny
