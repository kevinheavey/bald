import FrameFinish
import FrameTake

/-! `Renderer::render` writes the FDEs and CIEs of an x86-64 link as the reference does. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
namespace FrameWriter
variable {σ : Type} [Foreign σ] [Calls σ] {E : Bool}

/-- The relocations of an input section. -/
def relas (s : InputFrames (σ := σ)) : bald_reloc_records.Relocations := match s.relas with
  | .Borrowed r => r
  | .Sorted rows => .Full (alloc.vec.Vec.deref rows)

omit [Calls σ] in
theorem view_exact (s : InputFrames (σ := σ)) : SectionRelocations.view s.relas = ok (relas s) := by
  unfold SectionRelocations.view relas
  cases s.relas <;> rfl

noncomputable def offsets (s : InputFrames (σ := σ)) : List Std.U64 := (FrameTake.held (relas s)).map (·.r_offset)

omit [Calls σ] in
theorem lists (s : InputFrames (σ := σ)) : FrameRelocs.Lists
    (FrameRender.table bald_eh_frame.RelocOffsets.Insts.Bald_eh_frame_runsRelocsOffsets) (relas s) (offsets s) := by
  have rows := FrameTake.rows (relas s)
  obtain ⟨n,count,is⟩ := rows.count
  refine ⟨⟨n,count,by rw [is,offsets,List.length_map]⟩,fun i x h => ?_⟩
  simp only [offsets,List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨r,h,rfl⟩ := h
  simp only [FrameRender.table,bald_eh_frame.RelocOffsets.Insts.Bald_eh_frame_runsRelocsOffsets.offset,rows.at_ i r h,bind_ok]

/-- An input section as `FragContext::open` finds it, with its relocations in order. -/
structure Opened (c : FragContext (σ := σ)) (s : InputFrames (σ := σ)) : Prop where
  finds : FragContext.open c s.id = ok (.Ok s)
  sorted : (offsets s).Pairwise (·.val ≤ ·.val)

/-- The renderer between two records. -/
structure Ready (c : FragContext (σ := σ)) (frags : Slice bald_layout_script_types.Frag) (collect : Bool)
    (w : Renderer (σ := σ) false false E) : Prop where
  context : w.context = c
  frags : w.frags = frags
  collect : w.collect_fdes = collect
  section_ : ∀ s, w.section = some s → Opened c s ∧ FrameCursor.Good (offsets s) ⟨w.cursor.next,w.cursor.end⟩
  kind : w.last_kind.1 = 0#u32 ∨ bald_output_eh_record.bald_output_eh_reloc.kind E .X86_64 w.last_kind.1 c.layout.lld = ok w.last_kind.2

theorem same_section (a b : bald_input_types.InputSectionId) :
    ∃ same, bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  by_cases h : a1 = b1 <;> simp [bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,
    bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,h]

theorem enter_exact {c : FragContext (σ := σ)} {frags : Slice bald_layout_script_types.Frag} {collect : Bool}
    {w : Renderer (σ := σ) false false E} (ready : Ready c frags collect w) {s : InputFrames (σ := σ)} (opened : Opened c s) :
    ∃ w', Renderer.enter w s.id = ok (.Ok (),w') ∧ Ready c frags collect w' ∧ w'.section = some s ∧ w'.written = w.written := by
  have fresh : w.section = none ∨ (∃ t, w.section = some t ∧ t.id ≠ s.id) →
      ∃ w', Renderer.enter w s.id = ok (.Ok (),w') ∧ Ready c frags collect w' ∧ w'.section = some s ∧ w'.written = w.written := by
    intro h
    have off : core.option.Option.is_some_and (Renderer.enter.closure.Insts.CoreOpsFunctionFnOnceTupleShared1InputFramesBool false false E)
        w.section s.id = ok false := by
      rcases h with h | ⟨t,h,other⟩
      · rw [h]; rfl
      · obtain ⟨b,run,is⟩ := same_section t.id s.id
        obtain rfl : b = false := by rw [← Bool.not_eq_true,is]; exact other
        rw [h]
        exact run
    refine ⟨{ w with «section» := some s, cursor := ⟨core.default.DefaultUsize.default,none⟩ },?_,
      ⟨ready.context,ready.frags,ready.collect,fun t h => ?_,ready.kind⟩,rfl,rfl⟩
    · simp only [Renderer.enter,core.option.Option.as_ref,bind_ok,off,Bool.false_eq_true,ite_false,ready.context,opened.finds,
        core.result.Result.Insts.CoreOpsTry.branch,bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor.Insts.CoreDefaultDefault.default,
        core.option.Option.Insts.CoreDefaultDefault.default]
    · obtain rfl : s = t := by simpa using h
      exact ⟨opened,fun e h => by cases h⟩
  cases known : w.section with
  | none => exact fresh (.inl known)
  | some t =>
    by_cases same : t.id = s.id
    · obtain ⟨before,_⟩ := ready.section_ t known
      have finds := before.finds
      rw [same,opened.finds] at finds
      obtain rfl : s = t := by simpa using finds
      obtain ⟨b,run,is⟩ := same_section s.id s.id
      obtain rfl : b = true := is.mpr rfl
      refine ⟨w,?_,ready,known,rfl⟩
      simp only [Renderer.enter,core.option.Option.as_ref,bind_ok,known,core.option.Option.is_some_and,
        Renderer.enter.closure.Insts.CoreOpsFunctionFnOnceTupleShared1InputFramesBool.call_once,run,ite_true]
    · exact fresh (.inr ⟨t,known,same⟩)

/-- The relocations that `render` gives a record are those inside it. -/
theorem take_here (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} {s : InputFrames (σ := σ)} (opened : Opened c s)
    (cursor : bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor) (good : FrameCursor.Good (offsets s) ⟨cursor.next,cursor.end⟩)
    (start stop : Std.U64) (order : start.val ≤ stop.val) :
    ∃ first next cursor' r, bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor.take (σ := σ)
        bald_eh_frame.RelocOffsets.Insts.Bald_eh_frame_runsRelocsOffsets cursor (relas s) start stop = ok ((first,next),cursor') ∧
      FrameCursor.Good (offsets s) ⟨cursor'.next,cursor'.end⟩ ∧
      bald_reloc_records.Relocations.slice (core.slice.index.SliceIndexRangeUsizeSlice bald_elf_abi.Rela)
        (core.slice.index.SliceIndexRangeUsizeSlice bald_reloc_records.CompactRela) (relas s) { start := first, «end» := next } = ok r ∧
      first.val ≤ next.val ∧ (FrameTake.held r).length = next.val-first.val ∧
      (∀ k, k < next.val-first.val → (FrameTake.held r)[k]? = (FrameTake.held (relas s))[first.val+k]?) ∧
      ∀ (k : Nat) x, (FrameTake.held (relas s))[k]? = some x →
        (first.val ≤ k ∧ k < next.val ↔ start.val ≤ x.r_offset.val ∧ x.r_offset.val < stop.val) := by
  obtain ⟨first,next,cursor',run,good',low,inside,all⟩ :=
    FrameCursor.take_exact (lists s) opened.sorted ⟨cursor.next,cursor.end⟩ good start stop order
  have inside : next.val ≤ (FrameTake.held (relas s)).length := by simpa [offsets] using inside
  obtain ⟨r,cut,is⟩ := FrameTake.slice_exact (relas s) first next low inside
  refine ⟨first,next,⟨cursor'.next,cursor'.end⟩,r,by rw [linked.take,run]; simp only [bind_ok,uncurry_apply_pair],good',cut,low,?_,fun k h => ?_,fun k x h => ?_⟩
  · rw [is,List.length_drop,List.length_take]; omega
  · rw [is,List.getElem?_drop,List.getElem?_take]
    simp only [show first.val+k < next.val by omega,ite_true]
  · exact all k x.r_offset (by simp [offsets,h])

/-- An x86-64 link that deletes no code and records no places for an incremental one. -/
structure Static (c : FragContext (σ := σ)) : Prop where
  arch : c.layout.arch = .X86_64
  kept : bald_layout_placement.Deletions.is_empty (σ := σ) c.layout.deletions = ok true
  alone : c.recording = false

/-- The record `frag` of input section `s` has the bytes `raw` there and goes to address `place`. The link does not convert it. -/
structure Here (E : Bool) (c : FragContext (σ := σ)) (frag : bald_layout_script_types.Frag) (s : InputFrames (σ := σ)) (raw : Slice Std.U8)
    (place : Std.U64) : Prop where
  id : s.id = frag.section
  machine : s.obj.e_machine = 62#u16
  opened : Opened c s
  inside : frag.in_off.val+frag.len.val ≤ s.bytes.val.length
  small : frag.in_off.val+frag.len.val < 2^32
  raw : raw.val = (s.bytes.val.drop frag.in_off.val).take frag.len.val
  place : place.val = c.osec.addr.val+c.layout.eh.base.val+frag.out_off.val
  copied : rewritten E c.layout.eh frag = ok none

/-- The relocated fields of a record that the link does not convert. -/
def fields (E : Bool) (c : FragContext (σ := σ)) (record : Std.Usize) (frag : bald_layout_script_types.Frag) (s : InputFrames (σ := σ))
    (raw : Slice Std.U8) (place : Std.U64) (r : bald_reloc_records.Relocations) : Fields (σ := σ) false E :=
  { context := c, record, frag, obj := s.obj, relas := r, values := s.values, symbol_flags := s.symbol_flags, len := raw.len, bytes := raw,
    rewrite := none, frag_addr := place }

/-- What `render` does after its relocations. -/
def after (frag : bald_layout_script_types.Frag) (s : InputFrames (σ := σ)) (c : FragContext (σ := σ)) (place : Std.U64)
    (r : bald_reloc_records.Relocations) (w : Renderer (σ := σ) false false E) (last_kind : Std.U32 × Option bald_output_eh_record.bald_output_eh_reloc.Field)
    (cursor : bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor) (out : Slice Std.U8) :
    Result (core.result.Result Unit Halt × Renderer (σ := σ) false false E × Slice Std.U8) :=
  match frag.kind with
  | .Cie _ => ok (.Ok (),{ w with cursor := cursor, last_kind := last_kind },out)
  | .Fde cie pc_enc => do
    let (r2,wr,out2) ← Fde.finish false false { obj := s.obj, relas := r, frag, pc_enc, addr := place, copied := true } c (UScalar.cast .Usize cie)
      w.collect_fdes w.written out
    match r2 with
    | .Ok _ => ok (.Ok (),{ w with written := wr, cursor := cursor, last_kind := last_kind },out2)
    | .Err e => ok (.Err (.Failed e),{ w with written := wr, cursor := cursor, last_kind := last_kind },out2)

theorem sum32 {a b c : Std.U32} (h : c.val = a.val+b.val) : a + b = ok c ∧ Std.U32.wrapping_add a b = c := by
  have low : c.val < 2^32 := c.hBounds
  constructor
  · obtain ⟨z,run,is⟩ := Straight.result (Std.U32.add_spec (x := a) (y := b) (by scalar_tac))
    rw [run,UScalar.eq_of_val_eq (by omega : z.val = c.val)]
  · refine UScalar.eq_of_val_eq ?_
    refine (UScalar.wrapping_add_val_eq (ty := .U32) a b).trans ?_
    rw [← h]
    exact Nat.mod_eq_of_lt (by scalar_tac)

theorem unconverted {frag : bald_layout_script_types.Frag} (plain : ∀ k, frag.kind = .Cie k → k = 0#u32) (elf32 : Bool) :
    relative_encoding frag elf32 = ok none := by
  unfold relative_encoding
  cases k : frag.kind with
  | Cie a =>
    obtain rfl := plain a k
    rfl
  | Fde a b => rfl

/-- The rest of `render`, given what the relocations gave. -/
def rest (record : Std.Usize) (frag : bald_layout_script_types.Frag) (s : InputFrames (σ := σ)) (c : FragContext (σ := σ)) (raw : Slice Std.U8)
    (place : Std.U64) (r : bald_reloc_records.Relocations) (n : Std.Usize) (w : Renderer (σ := σ) false false E)
    (cursor : bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor) (out : Slice Std.U8) :
    Result (core.result.Result Unit Halt × Renderer (σ := σ) false false E × Slice Std.U8) := do
  let (q,v,out') ← _root_.bald_eh_frame_runs.stores.relocate false
    (FrameRender.rows (Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt (σ := σ) false E))
    { fields := fields E c record frag s raw place r, last_kind := w.last_kind } 0#usize n raw none out
  match q with
  | .Ok _ => after frag s c place r w v.last_kind cursor out'
  | .Err e => ok (.Err e,{ w with cursor := cursor },out')

theorem render_exact (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} {frags : Slice bald_layout_script_types.Frag} {collect : Bool}
    {w : Renderer (σ := σ) false false E} (ready : Ready c frags collect w) {record : Std.Usize} {frag : bald_layout_script_types.Frag}
    (at_ : frags.val[record.val]? = some frag) {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : Here E c frag s raw place)
    (plain : ∀ k, frag.kind = .Cie k → k = 0#u32) (out : Slice Std.U8) :
    ∃ w' r cursor n first, Ready c frags collect w' ∧ w'.section = some s ∧ w'.written = w.written ∧
      FrameCursor.Good (offsets s) ⟨cursor.next,cursor.end⟩ ∧ r.len = ok n ∧ n.val = (FrameTake.held r).length ∧
      (∀ k, k < n.val → (FrameTake.held r)[k]? = (FrameTake.held (relas s))[first+k]?) ∧
      (∀ (k : Nat) x, (FrameTake.held (relas s))[k]? = some x →
        (first ≤ k ∧ k < first+n.val ↔ frag.in_off.val ≤ x.r_offset.val ∧ x.r_offset.val < frag.in_off.val+frag.len.val)) ∧
      Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = rest record frag s c raw place r n w' cursor out := by
  obtain ⟨w',enter,ready',entered,written⟩ := enter_exact ready here.opened
  rw [here.id] at enter
  have in_ : (UScalar.cast .Usize frag.in_off : Std.Usize).val = frag.in_off.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  obtain ⟨stop,isStop⟩ : ∃ e : Std.U32, e.val = frag.in_off.val+frag.len.val :=
    ⟨⟨BitVec.ofNat 32 (frag.in_off.val+frag.len.val)⟩,Nat.mod_eq_of_lt here.small⟩
  have out_ : (UScalar.cast .Usize stop : Std.Usize).val = stop.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  obtain ⟨raw',cut,isRaw,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨UScalar.cast .Usize frag.in_off,UScalar.cast .Usize stop⟩ s.bytes (by change (UScalar.cast .Usize frag.in_off : Std.Usize) ≤ _; scalar_tac)
    (by change (UScalar.cast .Usize stop : Std.Usize).val ≤ s.bytes.val.length; rw [out_,isStop]; exact here.inside))
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s.bytes
      { start := UScalar.cast .Usize frag.in_off, «end» := UScalar.cast .Usize stop } = ok raw' := cut
  obtain rfl : raw' = raw := Slice.ext _ _ (by
    rw [isRaw,here.raw]
    change s.bytes.val.slice (UScalar.cast .Usize frag.in_off : Std.Usize).val (UScalar.cast .Usize stop : Std.Usize).val = _
    rw [in_,out_,isStop,List.slice]
    congr 1; omega)
  obtain ⟨base,isBase⟩ : ∃ b : Std.U64, b.val = c.osec.addr.val+c.layout.eh.base.val :=
    ⟨⟨BitVec.ofNat 64 (c.osec.addr.val+c.layout.eh.base.val)⟩,Nat.mod_eq_of_lt (by have := place.hBounds; have := here.place; scalar_tac)⟩
  have first_ := FrameFinish.sum isBase
  have second := FrameFinish.sum (a := base) (b := frag.out_off) (c := place) (by rw [here.place,isBase])
  have start : (core.convert.num.FromU64U32.from frag.in_off).val = frag.in_off.val := by simp
  have size : (core.convert.num.FromU64U32.from frag.len).val = frag.len.val := by simp
  obtain ⟨end_,isEnd⟩ : ∃ e : Std.U64, e.val = frag.in_off.val+frag.len.val :=
    ⟨⟨BitVec.ofNat 64 (frag.in_off.val+frag.len.val)⟩,Nat.mod_eq_of_lt (by have := here.small; omega)⟩
  have third := FrameFinish.sum (a := core.convert.num.FromU64U32.from frag.in_off) (b := core.convert.num.FromU64U32.from frag.len)
    (c := end_) (by rw [start,size,isEnd])
  have narrow := sum32 isStop
  obtain ⟨first,next,cursor,r,take,good,slice,low,len,same,all⟩ := take_here linked here.opened w'.cursor (ready'.section_ s entered).2
    (core.convert.num.FromU64U32.from frag.in_off) end_ (by rw [start,isEnd]; omega)
  obtain ⟨n,count,isN⟩ := (FrameTake.rows r).count
  refine ⟨w',r,cursor,n,first.val,ready',entered,written,good,count,isN,fun k h => same k (by omega),fun k x h => ?_,?_⟩
  · have := all k x h
    rw [start,isEnd] at this
    rw [← this]; omega
  · have lifted : (∀ x : Std.U64, lift x = ok x) ∧ (∀ x : Std.U32, lift x = ok x) ∧ ∀ x : Std.Usize, lift x = ok x :=
      ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    unfold Renderer.Insts.Bald_eh_frame_runsRenderHalt.render rest
    simp only [ready.frags,FrameRender.index_ at_ rfl,bind_ok,enter,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,entered,
      view_exact,lifted,narrow,cut,ready.context,here.copied,contents,first_,second,third,take,slice,
      unconverted plain,count,linked.relocate]
    refine congrArg (Std.bind _) (funext fun ⟨q,v,out'⟩ => ?_)
    cases q with
    | Err e =>
      simp only [uncurry_apply_pair,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rfl
    | Ok u =>
      simp only [uncurry_apply_pair,bind_ok,after]
      cases frag.kind with
      | Cie a => simp only [← entered]
      | Fde cie enc =>
        simp only [bald_layout_script_types.EhFrameFragmentId.index,bind_ok,entered,core.option.Option.is_none,Option.isNone_none]
        refine congrArg (Std.bind _) (funext fun ⟨q2,v2,out2⟩ => ?_)
        cases q2 <;> simp only [uncurry_apply_pair,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Halt.Insts.CoreConvertFromError.from]

/-- What one record adds to the rows of the table. -/
def row (collect : Bool) (size : Nat) (start place : Std.U64) : List (Std.U64 × Std.U64) :=
  if collect ∧ size ≠ 0 then [(start,place)] else []

/-- **`render` writes an FDE as the reference does, and its row of the table.** Its input section has one relocation inside the FDE, for its
code address, apart from those of type 0. -/
theorem fde_exact (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag}
    {collect : Bool} {record : Std.Usize} {frag : bald_layout_script_types.Frag} (at_ : frags.val[record.val]? = some frag)
    {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : Here E c frag s raw place)
    {cie : bald_layout_script_types.EhFrameFragmentId} (kind : frag.kind = .Fde cie 0x1b#u8) {g : bald_layout_script_types.Frag}
    (owner : c.layout.eh.frags.val[cie.val]? = some g) {live : LinkReference.Frames.Live} (reads : FrameImage.Reads raw.val live)
    {one : Nat} {x : bald_elf_abi.Rela} (known : (FrameTake.held (relas s))[one]? = some x) {symbol : Std.U64} {addend : Std.I64}
    (names : FrameRender.Names (fields E c record frag s raw place (relas s)) x symbol addend)
    (quiet : ∀ k y, (FrameTake.held (relas s))[k]? = some y → k ≠ one → frag.in_off.val ≤ y.r_offset.val →
      y.r_offset.val < frag.in_off.val+frag.len.val → y.rtype = ok 0#u32)
    (target : (symbol.val : Int)+addend.val = live.span.start) (after_ : g.out_off.val ≤ frag.out_off.val)
    (room : place.val+8 < 18446744073709551616) (short : frag.out_off.val+4 < 4294967296)
    (low : live.span.start < 2^63 ∧ place.val+8 < 2^63) {start cieAddr : Std.U64}
    (isStart : start.val = live.span.start)
    (isCie : cieAddr.val = c.osec.addr.val+c.layout.eh.base.val+g.out_off.val) {back : Std.U32}
    (points : _root_.bald_output_eh_reloc.cie_pointer place cieAddr = ok (some back)) :
    FrameImage.Wrote (c.osec.addr.val+c.layout.eh.base.val) g.out_off.val frag.out_off.val live
        (FrameFieldStore.made raw.val back symbol addend place) ∧
      ∀ (w : Renderer (σ := σ) false false E) (out : Slice Std.U8), Ready c frags collect w → out.val.length = raw.val.length →
        w.written.fdes.val.length < Std.Usize.max →
        ∃ q w' out', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (q,w',out') ∧ out'.val.length = raw.val.length ∧
          (∀ e, q = .Err e → (∃ x, e = .Failed x) ∧ ¬∃ v, LinkReference.Frames.relative live.span.start (place.val+8) = .ok v) ∧
          (q = .Ok () → Ready c frags collect w' ∧ out'.val = FrameFieldStore.made raw.val back symbol addend place ∧
            w'.written.fdes.val = w.written.fdes.val ++ row collect live.span.size start place ∧
            ∃ v, LinkReference.Frames.relative live.span.start (place.val+8) = .ok v) := by
  have isPlace := here.place
  have plain : ∀ k, frag.kind = .Cie k → k = 0#u32 := fun k h => by rw [kind] at h; cases h
  have len : raw.val.length = frag.len.val := by
    rw [here.raw,List.length_take,List.length_drop]; have := here.inside; omega
  have long_ : 16 ≤ raw.val.length := by rw [reads.length]; omega
  have order : frag.in_off.val ≤ x.r_offset.val ∧ x.r_offset.val < frag.in_off.val+frag.len.val := by
    have at8 : x.r_offset.val = frag.in_off.val+8 := names.at_
    omega
  have code : ∀ (w' : Renderer (σ := σ) false false E) (r : bald_reloc_records.Relocations) (n : Std.Usize) (first : Nat),
      r.len = ok n → n.val = (FrameTake.held r).length →
      (∀ k, k < n.val → (FrameTake.held r)[k]? = (FrameTake.held (relas s))[first+k]?) →
      (∀ (k : Nat) y, (FrameTake.held (relas s))[k]? = some y →
        (first ≤ k ∧ k < first+n.val ↔ frag.in_off.val ≤ y.r_offset.val ∧ y.r_offset.val < frag.in_off.val+frag.len.val)) →
      first ≤ one ∧ one-first < n.val ∧
      FrameFieldStore.Code (FrameRender.rows (Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt (σ := σ) false E))
        (FrameRender.Cached (fields E c record frag s raw place r)) (0#usize : Std.Usize).val n.val (one-first)
        (core.convert.num.FromU64U32.from frag.in_off) raw.len symbol place addend
        (fun e => (∃ x, e = .Failed x) ∧ ¬∃ v, LinkReference.Frames.relative live.span.start (place.val+8) = .ok v) := by
    intro w' r n first count isN same all
    have mine := (all one x known).mpr order
    refine ⟨mine.1,by omega,?_⟩
    refine FrameRender.stores linked (f := fields E c record frag s raw place r) ⟨fixed.arch,here.machine,rfl⟩ (fun i _ up => ?_)
      (by change 12 ≤ raw.val.length; omega) (by change raw.val.length+4 < 2^64; have := frag.len.hBounds; rw [len]; scalar_tac) (by change place.val+8 < 2^64; omega)
      (fun _ _ p isP none_ e => ⟨⟨e,rfl⟩,FrameFieldStore.far none_ target isP⟩)
    have here_ : i.val < (FrameTake.held r).length := by omega
    have get : (FrameTake.held r)[i.val]? = some ((FrameTake.held r)[i.val]) := List.getElem?_eq_getElem here_
    refine ⟨_,(FrameTake.rows r).at_ i _ get,?_⟩
    have was := (same i.val up).symm.trans get
    by_cases eq : i.val = one-first
    · rw [ite_eq_left eq]
      rw [show first+i.val = one by omega,known] at was
      rw [← Option.some.inj was]
      exact ⟨names.kind,names.at_,names.known⟩
    · rw [ite_eq_right eq]
      have inside := (all _ _ was).mp ⟨by omega,by omega⟩
      exact quiet _ _ was (by omega) inside.1 inside.2
  have wrote : FrameImage.Wrote (c.osec.addr.val+c.layout.eh.base.val) g.out_off.val frag.out_off.val live
      (FrameFieldStore.made raw.val back symbol addend place) := by
    refine FrameFieldStore.made_exact raw reads isPlace isCie target (by rw [← isPlace]; omega) points
  constructor
  · exact wrote
  · intro w out ready size space
    obtain ⟨w',r,cursor,n,first,ready',entered,written,good,count,isN,same,all,run⟩ := render_exact linked ready at_ here plain out
    obtain ⟨from_,upto,code⟩ := code w' r n first count isN same all
    obtain ⟨_,gives⟩ := FrameFieldStore.wrote (inst := FrameRender.rows (Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt (σ := σ) false E))
      (first := 0#usize) (last := n) raw reads isPlace isCie target
      (by rw [← isPlace]; omega) (Nat.zero_le _) (Nat.zero_le _) upto code points
    obtain ⟨q,v,out',ran,size',bad,held⟩ := gives out { fields := fields E c record frag s raw place r, last_kind := w'.last_kind } size
      ⟨rfl,ready'.kind⟩
    rw [run,rest,ran]
    simp only [bind_ok,uncurry_apply_pair]
    cases q with
    | Err e => exact ⟨_,_,_,rfl,size',bad,fun h => by cases h⟩
    | Ok u =>
      obtain ⟨inv,done_,link_,isDone,reach⟩ := held rfl
      rw [← isPlace] at reach
      have reach := reach low
      have madeLen : (FrameFieldStore.made raw.val back symbol addend place).length = raw.val.length := by
        have one_ := LeFields.bytes_length back
        have two := LeFields.bytes_length (FrameFieldStore.stored symbol addend place)
        unfold FrameFieldStore.made
        rw [List.length_append,List.length_append,List.length_append,List.length_take,List.length_drop,one_,two]
        omega
      obtain ⟨tail,_,isTail⟩ := FrameFinish.tail_from done_ (by rw [isDone,madeLen]; omega)
      obtain ⟨a,isA⟩ : ∃ a : Std.U64, a.val = c.osec.addr.val+c.layout.eh.base.val+frag.out_off.val+8 :=
        ⟨⟨BitVec.ofNat 64 (place.val+8)⟩,by rw [← isPlace]; exact Nat.mod_eq_of_lt room⟩
      obtain ⟨pc,decode,isPc⟩ := FrameFinish.pc_exact wrote after_ (by rw [← isPlace]; exact room) short (by rw [← isPlace]; exact reach)
        (by rw [← isStart]; exact start.hBounds) tail (by rw [isTail,isDone]) a isA
      obtain rfl : pc = start := UScalar.eq_of_val_eq (by rw [isPc,isStart])
      have loc := FrameFinish.location_exact linked { obj := s.obj, relas := r, frag, pc_enc := 0x1b#u8, addr := place, copied := true } done_ tail
        (by rw [isDone,madeLen]; omega) isTail a (by rw [isA,isPlace]) decode
      obtain ⟨fdes,finish,isFdes⟩ := FrameFinish.finish_exact linked { obj := s.obj, relas := r, frag, pc_enc := 0x1b#u8, addr := place, copied := true } c
        (UScalar.cast .Usize cie) w'.collect_fdes w'.written out' done_ fixed.arch fixed.kept fixed.alone
        (by rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)]; exact owner) isCie points link_ loc (by rw [written]; exact space)
      have gave : after frag s c place r w' v.last_kind cursor out' =
          ok (.Ok (),{ w' with written := { w'.written with fdes := fdes }, cursor := cursor, last_kind := v.last_kind },done_) := by
        simp only [after,kind,finish,bind_ok,uncurry_apply_pair]
      refine ⟨_,_,_,gave,by rw [isDone,madeLen],(fun _ h => by cases h),fun _ => ⟨⟨ready'.context,ready'.frags,ready'.collect,fun t h => ?_,?_⟩,isDone,?_,reach⟩⟩
      · rw [entered] at h
        obtain rfl := Option.some.inj h
        exact ⟨here.opened,good⟩
      · exact inv.2
      · rw [isFdes,written,ready'.collect,row]
        by_cases zero : live.span.size = 0 <;> cases collect <;> simp [zero]

/-- **`render` copies a CIE.** Its input section has no relocations inside it, apart from those of type 0. -/
theorem cie_exact (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag}
    {collect : Bool} {record : Std.Usize} {frag : bald_layout_script_types.Frag} (at_ : frags.val[record.val]? = some frag)
    {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : Here E c frag s raw place) (kind : frag.kind = .Cie 0#u32)
    (long_ : 12 ≤ frag.len.val) (room : place.val+8 < 2^64)
    (quiet : ∀ (k : Nat) y, (FrameTake.held (relas s))[k]? = some y → frag.in_off.val ≤ y.r_offset.val →
      y.r_offset.val < frag.in_off.val+frag.len.val → y.rtype = ok 0#u32)
    (w : Renderer (σ := σ) false false E) (out : Slice Std.U8) (ready : Ready c frags collect w) (size : out.val.length = raw.val.length) :
    ∃ q w' out', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (q,w',out') ∧ out'.val.length = raw.val.length ∧
      (∀ e, q ≠ .Err e) ∧ (q = .Ok () → Ready c frags collect w' ∧ out'.val = raw.val ∧ w'.written = w.written) := by
  have plain : ∀ k, frag.kind = .Cie k → k = 0#u32 := fun k h => by rw [kind] at h; cases h; rfl
  have len : raw.val.length = frag.len.val := by
    rw [here.raw,List.length_take,List.length_drop]; have := here.inside; omega
  obtain ⟨w',r,cursor,n,first,ready',entered,written,good,count,isN,same,all,run⟩ := render_exact linked ready at_ here plain out
  have code : FrameFieldStore.Code (FrameRender.rows (Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt (σ := σ) false E))
      (FrameRender.Cached (fields E c record frag s raw place r)) (0#usize : Std.Usize).val n.val n.val
      (core.convert.num.FromU64U32.from frag.in_off) raw.len 0#u64 place 0#i64 (fun _ => False) := by
    refine FrameRender.stores linked (f := fields E c record frag s raw place r) ⟨fixed.arch,here.machine,rfl⟩ (fun i _ up => ?_)
      (by change 12 ≤ raw.val.length; omega) (by change raw.val.length+4 < 2^64; have := frag.len.hBounds; rw [len]; scalar_tac) (by change place.val+8 < 2^64; omega)
      (fun _ lt => absurd lt (Nat.lt_irrefl _))
    have here_ : i.val < (FrameTake.held r).length := by omega
    have get : (FrameTake.held r)[i.val]? = some ((FrameTake.held r)[i.val]) := List.getElem?_eq_getElem here_
    refine ⟨_,(FrameTake.rows r).at_ i _ get,?_⟩
    have was := (same i.val up).symm.trans get
    have inside := (all _ _ was).mp ⟨by omega,by omega⟩
    rw [ite_eq_right (by omega)]
    exact quiet _ _ was inside.1 inside.2
  obtain ⟨q,v,out',ran,size',bad,held⟩ := FrameFieldStore.copied raw (Nat.zero_le _) code out
    { fields := fields E c record frag s raw place r, last_kind := w'.last_kind } size ⟨rfl,ready'.kind⟩
  rw [run,rest,ran]
  simp only [bind_ok,uncurry_apply_pair]
  cases q with
  | Err e => exact ⟨_,_,_,rfl,size',bad,fun h => by cases h⟩
  | Ok u =>
    obtain ⟨inv,is⟩ := held rfl
    refine ⟨.Ok (),{ w' with cursor := cursor, last_kind := v.last_kind },out',by simp only [after,kind],size',(fun _ h => by cases h),fun _ => ⟨⟨ready'.context,ready'.frags,ready'.collect,fun t h => ?_,?_⟩,is,written⟩⟩
    · rw [entered] at h
      obtain rfl := Option.some.inj h
      exact ⟨here.opened,good⟩
    · exact inv.2

#print axioms cie_exact
#print axioms fde_exact
#print axioms render_exact
#print axioms enter_exact
#print axioms take_here
end FrameWriter
