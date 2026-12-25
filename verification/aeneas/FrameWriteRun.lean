import FrameWriter
import FrameRuns

/-! `write_run` of `bald-output-eh-record` puts each record of an x86-64 link where the plan says, and collects its rows. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
namespace FrameWriteRun
variable {σ : Type} [Foreign σ] [Calls σ]
open FrameWriter (Ready)

/-- Whether the link wants rows for the table of `.eh_frame_hdr`. -/
def collects (c : FragContext (σ := σ)) : Bool :=
  (!c.layout.lld || match c.layout.eh.table with | .Omit => false | _ => true) &&
    match c.layout.sections with | some s => s.header.isSome | none => false

theorem new_exact (c : FragContext (σ := σ)) (frags : Slice bald_layout_script_types.Frag) (alone : c.recording = false) :
    ∃ w, Renderer.new false false false c frags = ok w ∧ Ready c frags (collects c) w ∧ w.written.fdes.val = [] := by
  unfold Renderer.new collects
  cases c.layout.lld <;> cases c.layout.eh.table <;> cases c.layout.sections <;>
    simp only [alone,bind_ok,lift,ite_true,ite_false,Bool.false_eq_true,not_false_eq_true,not_true_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,
      core.option.Option.is_some_and,Renderer.new.closure.Insts.CoreOpsFunctionFnOnceTupleFrameSectionsBool.call_once,
      bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default]
  all_goals first
    | (refine ⟨_,rfl,?_,rfl⟩; exact ⟨rfl,rfl,rfl,(fun _ h => by cases h),.inl rfl⟩)
    | (rename_i x; cases x.header <;>
        simp only [core.option.Option.is_some,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,ite_true,ite_false,bind_ok] <;>
        (refine ⟨_,rfl,?_,rfl⟩; exact ⟨rfl,rfl,rfl,(fun _ h => by cases h),.inl rfl⟩))

theorem clear_exact (s : Slice Std.U8) : ∃ s', Renderer.Insts.Bald_eh_frame_runsRenderHalt.clear false false false s = ok s' ∧
    s'.val = List.replicate s.val.length 0#u8 := by
  unfold Renderer.Insts.Bald_eh_frame_runsRenderHalt.clear bald_output_compare.scratch.clear_gap
  have iter : core.slice.Slice.iter s = ok ⟨s,0⟩ := rfl
  rw [iter,bind_ok,core.slice.iter.IteratorSliceIter.any_eq _ () (fun b => b != 0#u8) (fun _ => rfl) s 0]
  simp only [bind_ok,List.drop_zero]
  cases h : s.val.any (fun b => b != 0#u8) with
  | true =>
    obtain ⟨z,fill,_,is⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
    exact ⟨z,fill,is⟩
  | false =>
    refine ⟨s,rfl,List.eq_replicate_iff.mpr ⟨rfl,fun b m => ?_⟩⟩
    have := (List.any_eq_false.mp h) b m
    simpa only [bne_iff_ne,ne_eq,not_not] using this

/-- What record `i` becomes: `render` gives it these bytes and adds `new` to the rows of the table. -/
structure Renders (c : FragContext (σ := σ)) (frags : Slice bald_layout_script_types.Frag) (collect : Bool) (i len : Nat) (bytes : List Std.U8)
    (new : List (Std.U64 × Std.U64)) (fact : Prop := True) (wrong : Prop := True) : Prop where
  size : bytes.length = len
  short : new.length ≤ 1
  render : ∀ (record : Std.Usize) (w : Renderer (σ := σ) false false false) (out : Slice Std.U8), record.val = i → Ready c frags collect w →
    out.val.length = len → w.written.fdes.val.length < Std.Usize.max →
    ∃ q w' out', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (q,w',out') ∧ out'.val.length = len ∧
      (∀ e, q = .Err e → (∃ x, e = .Failed x) ∧ wrong) ∧
      (q = .Ok () → Ready c frags collect w' ∧ out'.val = bytes ∧ w'.written.fdes.val = w.written.fdes.val ++ new ∧ fact)

def spans (frags : Slice bald_layout_script_types.Frag) : FrameRuns.Spans := frags.val.map fun f => (f.out_off,core.convert.num.FromU64U32.from f.len)

/-- The rows of the first `n` records. -/
def rowsOf (new : Nat → List (Std.U64 × Std.U64)) (n : Nat) : List (Std.U64 × Std.U64) := ((List.range n).map new).flatten

theorem rows_next (new : Nat → List (Std.U64 × Std.U64)) (n : Nat) : rowsOf new (n+1) = rowsOf new n ++ new n := by
  simp [rowsOf,List.range_succ]

/-- **`write_run` gives each record its bytes, at its place in the run, and returns the rows of all records in order.** -/
theorem run_exact (linked : FrameRender.Linked σ) (c : FragContext (σ := σ)) (alone : c.recording = false)
    (frags : Slice bald_layout_script_types.Frag) (clear : Bool) (bytes : Nat → List Std.U8) (new : Nat → List (Std.U64 × Std.U64))
    {fact wrong : Nat → Prop} (renders : ∀ i f, frags.val[i]? = some f → Renders c frags (collects c) i f.len.val (bytes i) (new i) (fact i) (wrong i))
    {size : Nat} (fits : FrameRuns.Fits size 0 (spans frags)) (base : Std.Usize) (out : Slice Std.U8)
    (start : ∀ f, frags.val[0]? = some f → base.val ≤ f.out_off.val) (wide : base.val+out.val.length ≤ Std.Usize.max)
    (room : ∀ (i : Nat) f, frags.val[i]? = some f → f.out_off.val+f.len.val ≤ base.val+out.val.length) :
    ∃ r out', write_run (σ := σ) false clear false c frags 0#usize base out = ok (r,out') ∧ out'.val.length = out.val.length ∧
      (∀ e, r = .Err e → ∃ i f, frags.val[i]? = some f ∧ wrong i) ∧ ∀ w, r = .Ok w → w.fdes.val = rowsOf new frags.val.length ∧
        FrameFill.Left (spans frags) bytes clear 0 frags.val.length base.val 0 out.val out'.val := by
  have len : (Slice.len frags).val = frags.val.length := by simp
  have at_ (i : Nat) (p) (h : (spans frags)[i]? = some p) : ∃ f, frags.val[i]? = some f ∧ p = (f.out_off,core.convert.num.FromU64U32.from f.len) := by
    simp only [spans,List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨f,h,rfl⟩ := h
    exact ⟨f,h,rfl⟩
  have wide_ (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
  obtain ⟨w0,made,ready,none_⟩ := new_exact c frags alone
  have lists : FrameRuns.Lists ⟨Written.Insts.Bald_eh_frame_runsRecords.count,Written.Insts.Bald_eh_frame_runsRecords.span⟩
      ({ eh := c.layout.eh, frags } : Written false) (spans frags) := by
    refine ⟨⟨_,rfl,by rw [len,spans,List.length_map]⟩,fun i p h => ?_⟩
    obtain ⟨f,g,rfl⟩ := at_ _ _ h
    simp only [Written.Insts.Bald_eh_frame_runsRecords.span,FrameRender.index_ g rfl,bind_ok,lift,Bool.false_eq_true,ite_false]
  let Inv : Nat → Renderer (σ := σ) false false false → Prop := fun i w =>
    Ready c frags (collects c) w ∧ w.written.fdes.val = rowsOf new i ∧ (rowsOf new i).length ≤ i
  have writes : FrameFill.Writes ⟨Renderer.Insts.Bald_eh_frame_runsRenderHalt.render (σ := σ) (BE := false) (REPLAY := false) (EXTENDED := false),
      Renderer.Insts.Bald_eh_frame_runsRenderHalt.clear false false false⟩ Inv (spans frags) bytes (Slice.len frags).val
      (fun e => (∃ x, e = .Failed x) ∧ ∃ i f, frags.val[i]? = some f ∧ wrong i) := by
    refine ⟨fun i w p s low get ⟨ready,rows,short⟩ size => ?_,clear_exact⟩
    obtain ⟨f,known,rfl⟩ := at_ _ _ get
    obtain ⟨sized,few,render⟩ := renders _ f known
    have many := frags.property
    obtain ⟨q,w',s',run,len',bad,good⟩ := render i w s rfl ready (by rw [size,wide_]) (by rw [rows]; scalar_tac)
    refine ⟨q,w',s',run,by rw [len',size,wide_],fun e h => ⟨(bad e h).1,_,f,known,(bad e h).2⟩,fun h => ?_⟩
    obtain ⟨ready',is,rows',_⟩ := good h
    refine ⟨is,ready',by rw [rows',rows,rows_next],?_⟩
    rw [rows_next,List.length_append]; omega
  obtain ⟨r,w',out',run,len',kind,_,good⟩ := FrameFill.fill_exact lists size fits clear 0#usize (Slice.len frags) base w0 out writes (by simp)
    (by rw [len,spans,List.length_map]) (fun p _ h => by obtain ⟨f,g,rfl⟩ := at_ _ _ h; exact start f g) wide
    (fun i p _ h => by obtain ⟨f,g,rfl⟩ := at_ _ _ h; simpa only [wide_] using room i f g) ⟨ready,by rw [none_]; rfl,Nat.le_refl _⟩
  unfold write_run
  simp only [made,bind_ok,linked.fill,run,uncurry_apply_pair]
  rcases kind with rfl | ⟨e,rfl,⟨x,rfl⟩,far⟩
  · obtain ⟨⟨_,rows,_⟩,left⟩ := good rfl
    rw [len] at rows left
    exact ⟨_,_,rfl,len',(fun _ h => by cases h),fun w h => by cases h; exact ⟨rows,left⟩⟩
  · exact ⟨_,_,rfl,len',fun _ _ => far,fun w h => by cases h⟩

/-- The record `frag` of a section and what it stands for, `p`. One relocation inside an FDE matters: that of its code address. -/
inductive Source (c : FragContext (σ := σ)) (frag : bald_layout_script_types.Frag) : FrameImage.Piece → Prop
  | cie {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : FrameWriter.Here false c frag s raw place)
      (kind : frag.kind = .Cie 0#u32) (long_ : 12 ≤ frag.len.val) (room : place.val+8 < 2^64)
      (quiet : ∀ (k : Nat) y, (FrameTake.held (FrameWriter.relas s))[k]? = some y → frag.in_off.val ≤ y.r_offset.val →
        y.r_offset.val < frag.in_off.val+frag.len.val → y.rtype = ok 0#u32) : Source c frag (.cie (raw.val.map (·.val)))
  | fde {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : FrameWriter.Here false c frag s raw place)
      {cie : bald_layout_script_types.EhFrameFragmentId} (kind : frag.kind = .Fde cie 0x1b#u8) {g : bald_layout_script_types.Frag}
      (owner : c.layout.eh.frags.val[cie.val]? = some g) {live : LinkReference.Frames.Live} (reads : FrameImage.Reads raw.val live)
      {one : Nat} {x : bald_elf_abi.Rela} (known : (FrameTake.held (FrameWriter.relas s))[one]? = some x) {symbol : Std.U64} {addend : Std.I64}
      (names : ∀ record, FrameRender.Names (FrameWriter.fields false c record frag s raw place (FrameWriter.relas s)) x symbol addend)
      (quiet : ∀ (k : Nat) y, (FrameTake.held (FrameWriter.relas s))[k]? = some y → k ≠ one → frag.in_off.val ≤ y.r_offset.val →
        y.r_offset.val < frag.in_off.val+frag.len.val → y.rtype = ok 0#u32)
      (target : (symbol.val : Int)+addend.val = live.span.start) (after_ : g.out_off.val ≤ frag.out_off.val)
      (room : place.val+8 < 18446744073709551616) (short : frag.out_off.val+4 < 4294967296)
      (low : live.span.start < 2^63 ∧ place.val+8 < 2^63) {start cieAddr : Std.U64}
      (isStart : start.val = live.span.start) (some_ : live.span.size ≠ 0)
      (isCie : cieAddr.val = c.osec.addr.val+c.layout.eh.base.val+g.out_off.val) {back : Std.U32}
      (points : _root_.bald_output_eh_reloc.cie_pointer place cieAddr = ok (some back)) (bytes : List Nat) :
      Source c frag (.fde bytes g.out_off.val live)

/-- The bytes `a` are the record `p` at `off`. -/
def Holds (frames off : Nat) (p : FrameImage.Piece) (a : List Std.U8) : Prop :=
  match p with
  | .cie c => a.map (·.val) = c
  | .fde _ origin r => FrameImage.Wrote frames origin off r a

/-- A signed 32-bit distance leads from the record at `off` to its code. -/
def Reaches (frames off : Nat) : FrameImage.Piece → Prop
  | .cie _ => True
  | .fde _ _ r => ∃ v, LinkReference.Frames.relative r.span.start (frames+off+8) = .ok v

/-- Each record has the same bytes and rows in every run that it can be part of. -/
theorem renders_any (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} (fixed : FrameWriter.Static c) {collect : Bool}
    {frag : bald_layout_script_types.Frag} {p : FrameImage.Piece} (source : Source c frag p) :
    p.size = frag.len.val ∧ 0 < frag.len.val ∧ ∃ bytes new, (∀ (frags : Slice bald_layout_script_types.Frag) (i : Nat), frags.val[i]? = some frag →
        Renders c frags collect i frag.len.val bytes new (Reaches (c.osec.addr.val+c.layout.eh.base.val) frag.out_off.val p)
          (¬Reaches (c.osec.addr.val+c.layout.eh.base.val) frag.out_off.val p)) ∧
      Holds (c.osec.addr.val+c.layout.eh.base.val) frag.out_off.val p bytes ∧
      (collect = true → new.map (fun t => (t.1.val,t.2.val)) =
        (p.row (c.osec.addr.val+c.layout.eh.base.val) frag.out_off.val).toList.map fun r => (r.span.start,r.fde)) := by
  have sized {s raw place} (here : FrameWriter.Here false c frag s raw place) : raw.val.length = frag.len.val := by
    rw [here.raw,List.length_take,List.length_drop]; have := here.inside; omega
  cases source with
  | @cie s raw place here kind long_ room quiet =>
    have size := sized here
    refine ⟨by simpa [FrameImage.Piece.size] using size,by omega,raw.val,[],fun frags i at_ => ⟨size,by simp,?_⟩,rfl,fun _ => rfl⟩
    intro record w out is ready len _
    obtain ⟨q,w',out',run,len',bad,good⟩ := FrameWriter.cie_exact linked fixed (is ▸ at_) here kind long_ room quiet w out ready (len.trans size.symm)
    exact ⟨q,w',out',run,len'.trans size,fun e h => absurd h (bad e),fun h => by obtain ⟨a,b,c⟩ := good h; exact ⟨a,b,by rw [c]; simp,trivial⟩⟩
  | @fde s raw place here cie kind g owner live reads one x known symbol addend names quiet target after_ room short low start cieAddr isStart some_ isCie back points bytes =>
    have size := sized here
    have code (frags : Slice bald_layout_script_types.Frag) (record : Std.Usize) (at_ : frags.val[record.val]? = some frag) := FrameWriter.fde_exact linked fixed
      (frags := frags) (collect := collect) at_ here kind owner reads known (names record) quiet target after_ room short low isStart isCie points
    have wrote := (code (.from [frag] (by simp; scalar_tac)) 0#usize (by simp)).1
    have long_ := reads.length
    have made : (FrameFieldStore.made raw.val back symbol addend place).length = frag.len.val := by
      have four (v : Std.U32) : (LeFields.bytes v).val.length = 4 := LeFields.bytes_length v
      simp only [FrameFieldStore.made,List.length_append,List.length_take,List.length_drop,four]
      omega
    refine ⟨by rw [← size,reads.length]; rfl,by omega,_,FrameWriter.row collect live.span.size start place,fun frags i at_ => ⟨made,?_,?_⟩,wrote,?_⟩
    · unfold FrameWriter.row; split <;> simp
    · intro record w out is ready len room
      obtain ⟨q,w',out',run,len',bad,good⟩ := (code frags record (is ▸ at_)).2 w out ready (len.trans size.symm) room
      exact ⟨q,w',out',run,len'.trans size,by simpa only [Reaches,here.place] using bad,by simpa only [Reaches,here.place] using good⟩
    · intro c
      have := here.place
      simp only [FrameWriter.row,c,some_,ne_eq,not_false_eq_true,and_self,ite_true,FrameImage.Piece.row,Option.toList_some,List.map_cons,List.map_nil,isStart,this]

theorem renders (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} (fixed : FrameWriter.Static c)
    {frags : Slice bald_layout_script_types.Frag} {collect : Bool} {i : Nat} {frag : bald_layout_script_types.Frag}
    (at_ : frags.val[i]? = some frag) {p : FrameImage.Piece} (source : Source c frag p) :
    p.size = frag.len.val ∧ ∃ bytes new, Renders c frags collect i frag.len.val bytes new ∧
      Holds (c.osec.addr.val+c.layout.eh.base.val) frag.out_off.val p bytes ∧
      (collect = true → new.map (fun t => (t.1.val,t.2.val)) =
        (p.row (c.osec.addr.val+c.layout.eh.base.val) frag.out_off.val).toList.map fun r => (r.span.start,r.fde)) := by
  obtain ⟨size,_,bytes,new,any,holds,row⟩ := renders_any linked fixed (collect := collect) source
  obtain ⟨a,b,run⟩ := any frags i at_
  refine ⟨size,bytes,new,⟨a,b,fun record w out is ready len room => ?_⟩,holds,row⟩
  obtain ⟨q,w',out',ran,len',bad,good⟩ := run record w out is ready len room
  exact ⟨q,w',out',ran,len',fun e h => ⟨(bad e h).1,trivial⟩,fun h => ⟨(good h).1,(good h).2.1,(good h).2.2.1,trivial⟩⟩

/-- Bytes that hold every record at its offset are the image of them all. -/
theorem gathered (frames : Nat) (out : List Std.U8) : ∀ (ps : List FrameImage.Piece) (at_ : Nat), out.length = at_+(ps.map FrameImage.Piece.size).sum →
    (∀ (j off : Nat) p, (FrameImage.spots at_ ps)[j]? = some (off,p) → ∃ bytes : List Std.U8, bytes.length = p.size ∧
      Holds frames off p bytes ∧ ∀ t < p.size, out[off+t]? = bytes[t]?) → FrameImage.Placed frames at_ ps (out.drop at_)
  | [], at_, len, _ => List.drop_eq_nil_of_le (by simpa using len.le)
  | p :: ps, at_, len, each => by
    obtain ⟨bytes,size,holds,has⟩ := each 0 at_ p rfl
    simp only [List.map_cons,List.sum_cons] at len
    refine ⟨bytes,out.drop (at_+p.size),List.ext_getElem? fun k => ?_,
      gathered frames out ps _ (by omega) fun j off q h => each (j+1) off q (by simpa [FrameImage.spots] using h),holds⟩
    rw [List.getElem?_drop]
    by_cases h : k < bytes.length
    · rw [List.getElem?_append_left h,← has k (by omega)]
    · rw [List.getElem?_append_right (by omega),List.getElem?_drop]
      congr 1; omega

theorem spots_fit (size : Nat) : ∀ (ps : List FrameImage.Piece) (at_ : Nat) (spans : FrameRuns.Spans), at_+(ps.map FrameImage.Piece.size).sum ≤ size → size < 2^64 →
    spans.map (fun s => (s.1.val,s.2.val)) = (FrameImage.spots at_ ps).map (fun s => (s.1,s.2.size)) → FrameRuns.Fits size at_ spans
  | [], at_, [], room, _, _ => by simpa [FrameRuns.Fits] using room
  | p :: ps, at_, s :: spans, room, wide, same => by
    simp only [FrameImage.spots,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
    simp only [List.map_cons,List.sum_cons] at room
    obtain ⟨⟨a,b⟩,same⟩ := same
    refine ⟨by omega,by omega,?_⟩
    rw [a,b]
    exact spots_fit size ps _ spans (by omega) wide same

theorem gathered_rows (frames : Nat) : ∀ (ps : List FrameImage.Piece) (at_ : Nat) (new : Nat → List (Std.U64 × Std.U64)),
    (∀ j off p, (FrameImage.spots at_ ps)[j]? = some (off,p) → (new j).map (fun t => (t.1.val,t.2.val)) =
      (p.row frames off).toList.map fun r => (r.span.start,r.fde)) →
    (rowsOf new ps.length).map (fun t => (t.1.val,t.2.val)) = (FrameImage.pieceRows frames (FrameImage.spots at_ ps)).map fun r => (r.span.start,r.fde)
  | [], _, _, _ => rfl
  | p :: ps, at_, new, each => by
    have first := each 0 at_ p rfl
    have rest := gathered_rows frames ps (at_+p.size) (fun j => new (j+1)) fun j off q h => each (j+1) off q (by simpa [FrameImage.spots] using h)
    simp only [rowsOf,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.flatten_cons,List.map_append,first]
    rw [show FrameImage.pieceRows frames (FrameImage.spots at_ (p :: ps)) =
      (p.row frames at_).toList ++ FrameImage.pieceRows frames (FrameImage.spots (at_+p.size) ps) by
        simp only [FrameImage.pieceRows,FrameImage.spots,List.filterMap_cons]; cases p.row frames at_ <;> rfl,List.map_append]
    exact congrArg _ rest

theorem lower {size : Nat} : ∀ {a b : Nat} {ps : FrameRuns.Spans}, a ≤ b → FrameRuns.Fits size b ps → FrameRuns.Fits size a ps
  | _, _, [], le, h => Nat.le_trans le h
  | _, _, _ :: _, le, h => ⟨Nat.le_trans le h.1,h.2⟩

/-- **`write_run` leaves the records `ps` in the bytes from `base` on, and returns the rows of the table in their order.** With `base` 0
this can be all of `.eh_frame`. -/
theorem placed_exact (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} (fixed : FrameWriter.Static c)
    (frags : Slice bald_layout_script_types.Frag) (ps : List FrameImage.Piece) (clear : Bool) (base : Std.Usize)
    (places : frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots base.val ps).map (fun s => (s.1,s.2.size)))
    (sources : ∀ (i off : Nat) f p, frags.val[i]? = some f → (FrameImage.spots base.val ps)[i]? = some (off,p) → Source c f p)
    (out : Slice Std.U8) (len : out.val.length = (ps.map FrameImage.Piece.size).sum) (wide : base.val+out.val.length ≤ Std.Usize.max) :
    ∃ r out', write_run (σ := σ) false clear false c frags 0#usize base out = ok (r,out') ∧ out'.val.length = out.val.length ∧
      ∀ w, r = .Ok w → FrameImage.Placed (c.osec.addr.val+c.layout.eh.base.val) base.val ps out'.val ∧
        (collects c = true → w.fdes.val.map (fun t => (t.1.val,t.2.val)) =
          (FrameImage.pieceRows (c.osec.addr.val+c.layout.eh.base.val) (FrameImage.spots base.val ps)).map fun r => (r.span.start,r.fde)) := by
  have count : ∀ (ps : List FrameImage.Piece) (at_ : Nat), (FrameImage.spots at_ ps).length = ps.length := by
    intro ps; induction ps with
    | nil => intro _; rfl
    | cons p ps ih => intro at_; simp [FrameImage.spots,ih]
  have many : frags.val.length = ps.length := by
    have := congrArg List.length places
    simpa [count] using this
  have pair (i : Nat) (f) (h : frags.val[i]? = some f) : ∃ p, (FrameImage.spots base.val ps)[i]? = some (f.out_off.val,p) ∧ p.size = f.len.val := by
    have := congrArg (·[i]?) places
    simp only [List.getElem?_map,h,Option.map_some] at this
    obtain ⟨⟨off,p⟩,got,is⟩ := Option.map_eq_some_iff.mp this.symm
    simp only [Prod.mk.injEq] at is
    obtain ⟨rfl,size⟩ := is
    exact ⟨p,got,size⟩
  have back (i off : Nat) (p) (h : (FrameImage.spots base.val ps)[i]? = some (off,p)) : ∃ f, frags.val[i]? = some f ∧ f.out_off.val = off ∧ f.len.val = p.size := by
    have := congrArg (·[i]?) places
    simp only [List.getElem?_map,h,Option.map_some] at this
    obtain ⟨f,got,is⟩ := Option.map_eq_some_iff.mp this
    simp only [Prod.mk.injEq] at is
    exact ⟨f,got,is⟩
  let Good (i : Nat) (v : List Std.U8 × List (Std.U64 × Std.U64)) : Prop := ∀ f p, frags.val[i]? = some f →
    (FrameImage.spots base.val ps)[i]? = some (f.out_off.val,p) → Renders c frags (collects c) i f.len.val v.1 v.2 ∧
      Holds (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val p v.1 ∧
      (collects c = true → v.2.map (fun t => (t.1.val,t.2.val)) =
        (p.row (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val).toList.map fun r => (r.span.start,r.fde))
  have all : ∀ i, ∃ v, Good i v := by
    intro i
    cases h : frags.val[i]? with
    | none => exact ⟨([],[]),fun f p a => by rw [h] at a; cases a⟩
    | some f =>
      obtain ⟨p,got,size⟩ := pair i f h
      obtain ⟨_,bytes,new,a,b,d⟩ := renders linked fixed (collect := collects c) h (sources i _ f p h got)
      refine ⟨(bytes,new),fun f' p' a' b' => ?_⟩
      obtain rfl := Option.some.inj (h.symm.trans a')
      have := got.symm.trans b'
      simp only [Option.some.injEq,Prod.mk.injEq,true_and] at this
      subst this
      exact ⟨a,b,d⟩
  choose v good using all
  have small : base.val+out.val.length < 2^64 := by
    have : Std.Usize.max < 2^UScalarTy.Usize.numBits := by scalar_tac
    have : 2^UScalarTy.Usize.numBits ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by
      change System.Platform.numBits ≤ 64
      rcases System.Platform.numBits_eq with h | h <;> omega)
    omega
  have fits : FrameRuns.Fits (base.val+out.val.length) base.val (spans frags) := by
    refine spots_fit _ ps base.val _ (by omega) small ?_
    rw [← places,spans,List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp
  have at_ (i : Nat) (f) (h : frags.val[i]? = some f) : base.val ≤ f.out_off.val ∧ f.out_off.val+f.len.val ≤ base.val+out.val.length := by
    have := fits.member i (f.out_off,core.convert.num.FromU64U32.from f.len) (by simp [spans,h])
    simpa using ⟨this.1,this.2.1⟩
  obtain ⟨r,out',run,len',_,done_⟩ := run_exact linked c fixed.alone frags clear (fun i => (v i).1) (fun i => (v i).2)
    (fun i f h => by obtain ⟨p,got,_⟩ := pair i f h; exact (good i f p h got).1) (lower (Nat.zero_le _) fits) base out
    (fun f h => (at_ 0 f h).1) wide (fun i f h => (at_ i f h).2)
  refine ⟨r,out',run,len',fun w ok_ => ?_⟩
  obtain ⟨rows,left⟩ := done_ w ok_
  constructor
  · have all := gathered (c.osec.addr.val+c.layout.eh.base.val) (List.replicate base.val 0#u8 ++ out'.val) ps base.val (by simp; omega) fun j off p h => ?_
    · rwa [List.drop_left' (by simp)] at all
    obtain ⟨f,got,rfl,size⟩ := back j off p h
    obtain ⟨a,b,_⟩ := good j f p got h
    refine ⟨_,a.size.trans size,b,fun t lt => ?_⟩
    have := left.record j (f.out_off,core.convert.num.FromU64U32.from f.len) t (Nat.zero_le _) (List.getElem?_eq_some_iff.mp got).1
      (by simp [spans,got]) (by simpa using size ▸ lt)
    have low := (at_ j f got).1
    rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
    exact this
  · intro wants
    rw [rows,many]
    refine gathered_rows _ ps base.val _ fun j off p h => ?_
    obtain ⟨f,got,rfl,_⟩ := back j off p h
    exact (good j f p got h).2.2 wants

theorem size_append (ps qs : List FrameImage.Piece) : ((ps ++ qs).map FrameImage.Piece.size).sum =
    (ps.map FrameImage.Piece.size).sum+(qs.map FrameImage.Piece.size).sum := by simp

theorem spots_append : ∀ (ps qs : List FrameImage.Piece) (at_ : Nat), FrameImage.spots at_ (ps ++ qs) =
    FrameImage.spots at_ ps ++ FrameImage.spots (at_+(ps.map FrameImage.Piece.size).sum) qs
  | [], _, _ => by simp [FrameImage.spots]
  | p :: ps, qs, at_ => by simp [FrameImage.spots,spots_append ps qs,Nat.add_assoc]

theorem placed_append (frames : Nat) : ∀ (ps qs : List FrameImage.Piece) (at_ : Nat) (a b : List Std.U8), FrameImage.Placed frames at_ ps a →
    FrameImage.Placed frames (at_+(ps.map FrameImage.Piece.size).sum) qs b → FrameImage.Placed frames at_ (ps ++ qs) (a ++ b)
  | [], _, _, _, _, one, two => by
    have one : _ = [] := one
    subst one; simpa using two
  | p :: ps, qs, at_, _, b, ⟨x,y,is,rest,mine⟩, two => by
    refine ⟨x,y ++ b,by rw [is,List.append_assoc],placed_append frames ps qs _ y b rest ?_,mine⟩
    simpa [Nat.add_assoc] using two

/-- **The runs of several threads leave what one run over all records leaves.** Each has consecutive records, their bytes, and their
rows of the table. -/
theorem runs_join (frames : Nat) : ∀ (runs : List (List FrameImage.Piece × List Std.U8 × List (Std.U64 × Std.U64))) (at_ : Nat),
    (∀ k r, runs[k]? = some r → let start := at_+((runs.take k).map fun r => (r.1.map FrameImage.Piece.size).sum).sum
      FrameImage.Placed frames start r.1 r.2.1 ∧ r.2.2.map (fun t => (t.1.val,t.2.val)) =
        (FrameImage.pieceRows frames (FrameImage.spots start r.1)).map fun r => (r.span.start,r.fde)) →
    FrameImage.Placed frames at_ (runs.flatMap (·.1)) (runs.flatMap (·.2.1)) ∧ (runs.flatMap (·.2.2)).map (fun t => (t.1.val,t.2.val)) =
      (FrameImage.pieceRows frames (FrameImage.spots at_ (runs.flatMap (·.1)))).map fun r => (r.span.start,r.fde)
  | [], _, _ => ⟨rfl,rfl⟩
  | r :: runs, at_, each => by
    obtain ⟨one,rows⟩ := each 0 r rfl
    obtain ⟨rest,more⟩ := runs_join frames runs (at_+(r.1.map FrameImage.Piece.size).sum) fun k q h => by
      simpa [Nat.add_assoc] using each (k+1) q (by simpa using h)
    simp only [List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero] at one rows
    simp only [List.flatMap_cons]
    refine ⟨placed_append frames _ _ _ _ _ one rest,?_⟩
    rw [List.map_append,rows,more,spots_append,FrameImage.pieceRows,FrameImage.pieceRows,FrameImage.pieceRows,List.filterMap_append,List.map_append]

#print axioms run_exact
#print axioms runs_join
#print axioms placed_exact
end FrameWriteRun
