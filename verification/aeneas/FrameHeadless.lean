import FrameBare
import FrameJoined

/-! Links without `--eh-frame-hdr`, such as those of `gcc -static`: `write_eh_frame` puts the records into the file and makes no index. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh BaldStage LinkReference LinkReference.Frames
open FrameSections (Image bytes place same residual unbind lent_at fits_size no_plan pure_)
open FrameShipped (Is)
open FrameImage
namespace FrameHeadless
variable {ρ : Type} [_root_.bald_output_apply_types.Foreign ρ]
variable {σ : Type} [Foreign σ] [Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]
local notation "Out" => _root_.bald_output_apply_types.bald_layout_merge_types.OutputSection

/-- What layout has settled. The file has room for the section. -/
structure Room (out : Image) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) : Prop where
  sections : ∃ frame, layout.sections = some { frame, header := none } ∧
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index layout.outsecs frame = ok osec
  stored : osec.sh_type.val ≠ 8
  some_ : osec.size.val ≠ 0
  inside : layout.eh.base.val+layout.eh.size.val ≤ osec.size.val
  file : place osec+osec.size.val ≤ (bytes out).length
  high : osec.addr.val+osec.size.val ≤ Std.U64.max
  alone : layout.eh.generated = none

/-- **Without an index, `write_eh_frame` only gives the slice of the section to `write_records`.** -/
theorem steps {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec : bald_layout_merge_types.OutputSection (σ := σ)} (room : Room out layout osec)
    (alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false) :
    ∃ (old : Slice Std.U8) (back : Slice Std.U8 → Image), old.val.length = layout.eh.size.val ∧
      (∀ k < layout.eh.size.val, old.val[k]? = (bytes out)[place osec+layout.eh.base.val+k]?) ∧
      (∀ x, bytes (back x) = (bytes out).setSlice! (place osec+layout.eh.base.val) x.val) ∧
      (∀ e body, bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } false preserve old = ok (.Err e,body) →
        ∃ e', write_eh_frame par cache preserve out files layout = ok (.Err e',back body)) ∧
      (∀ w body, bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } false preserve old = ok (.Ok w,body) →
        write_eh_frame par cache preserve out files layout = ok (.Ok (),back body)) ∧
      ∀ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image) →
        ∃ w body, bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } false preserve old = ok (.Ok w,body) ∧
          image = back body := by
  obtain ⟨frame,secs,at_⟩ := room.sections
  obtain ⟨cr,read,quiet⟩ := alone
  have small := out.bytes.ptr.property
  have inside := room.inside
  have file := room.file
  have high := room.high
  have there : ¬ osec.size = 0#u64 := fun h => room.some_ (by rw [h]; simp)
  have nob : bald_layout_merge_types.OutputSection.is_nobits osec = ok false := by
    unfold bald_layout_merge_types.OutputSection.is_nobits
    rw [decide_eq_false (fun e => room.stored (by rw [e]; simp [bald_elf_types.SHT_NOBITS]))]
  have enough : ¬ core.num.U64.saturating_add layout.eh.base layout.eh.size > osec.size := by
    have : (core.num.U64.saturating_add layout.eh.base layout.eh.size).val ≤ layout.eh.base.val+layout.eh.size.val := by
      simp only [core.num.U64.saturating_add,UScalar.saturating_add]
      refine Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)
    scalar_tac
  obtain ⟨sum,add,wrap,sum_⟩ := Straight.plus64 osec.offset layout.eh.base (by
    have : Std.Usize.max ≤ Std.U64.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.U64.max,Std.U64.numBits,Std.Usize.numBits,h]
    simp only [place,bytes] at file; omega)
  obtain ⟨start,conv,start_⟩ := fits_size sum (by simp only [place,bytes] at file; omega)
  have start_ : start.val = place osec+layout.eh.base.val := by rw [start_,sum_]; rfl
  obtain ⟨size,conv',size_⟩ := fits_size layout.eh.size (by simp only [bytes] at file; omega)
  obtain ⟨stop,go,stop_⟩ : ∃ m, Std.Usize.checked_add start size = some m ∧ m.val = start.val+size.val := by
    have spec := Std.Usize.checked_add_bv_spec start size
    cases e : Std.Usize.checked_add start size with
    | none => rw [e] at spec; have : Std.Usize.max < start.val+size.val := spec; simp only [bytes] at file; omega
    | some m => rw [e] at spec; exact ⟨m,rfl,spec.2.1⟩
  have got : bald_parallel_write.image.ImageMut.get out { start, «end» := stop } = ok (some (.from ((bytes out).slice start.val stop.val) (Nat.le_trans (List.slice_length_le _ _ _) small))) := by
    unfold bald_parallel_write.image.ImageMut.get core.slice.index.SliceIndexRangeUsizeSlice.get
    have c : start ≤ stop ∧ stop.val ≤ out.bytes.ptr.length := ⟨by scalar_tac,by simp only [bytes] at file; change _ ≤ out.bytes.ptr.val.length; omega⟩
    rw [ite_eq_left c]
  obtain ⟨frames,add',wrap',frames_⟩ := Straight.plus64 osec.addr layout.eh.base (by omega)
  obtain ⟨last,go',_⟩ : ∃ m, Std.U64.checked_add frames layout.eh.size = some m ∧ m.val = frames.val+layout.eh.size.val := by
    have spec := Std.U64.checked_add_bv_spec frames layout.eh.size
    cases e : Std.U64.checked_add frames layout.eh.size with
    | none => rw [e] at spec; have : Std.U64.max < frames.val+layout.eh.size.val := spec; omega
    | some m => rw [e] at spec; exact ⟨m,rfl,spec.2.1⟩
  obtain ⟨old,back,lend,slice,put⟩ := lent_at out start stop (by omega) (by omega)
  have both := And.intro (And.intro (And.intro add wrap) (And.intro add' wrap')) @pure_
  have run : write_eh_frame par cache preserve out files layout = (do
      let (r,body) ← bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } false preserve old
      match r with
      | .Ok _ => ok (.Ok (),back body)
      | .Err e => ok (.Err e,back body)) := by
    unfold write_eh_frame
    simp only [same,secs,at_,bind_ok,nob,Bool.false_eq_true,ite_false,there,enough,both,
      bald_address_domains.FileOffset.Insts.CoreOpsArithAddU64FileOffset.add,Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,conv,conv',
      core.result.Result.map_err_ok,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or_else,go,go',got,read,quiet,lend,uncurry_apply_pair,
      core.option.Option.is_some,Option.isSome_none]
    congr 1
    funext ⟨r,body⟩
    cases r with
    | Err e => simp only [bind_ok,uncurry_apply_pair,residual]
    | Ok w => obtain ⟨_,_⟩ := w; simp only [bind_ok,uncurry_apply_pair,no_plan room.alone]
  refine ⟨old,back,by rw [slice,List.slice_length]; omega,fun k lt => ?_,fun x => by rw [put,start_],fun e body h => ?_,fun w body h => by rw [run,h]; simp,fun image h => ?_⟩
  · rw [slice,List.slice,List.getElem?_take_of_lt (by omega),List.getElem?_drop,start_]
  · rw [run,h]; exact ⟨e,by simp⟩
  · rw [run] at h
    obtain ⟨⟨r,body⟩,h1,h⟩ := unbind h
    cases r with
    | Err e => simp at h
    | Ok w => exact ⟨w,body,h1,by simpa using h.symm⟩

/-- What layout has settled for one link. `c` is the same in the types of the translation that proves `write_records`. -/
structure Settled (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (out : Image) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  room : Room out layout osec
  /-- The link is not an incremental one. -/
  alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false
  same : FrameStored.Same par { files, layout, osec, recording := false } c
  linked : FrameRender.Linked τ
  shared : FrameThreads.Shared τ
  fixed : FrameWriter.Static c
  whole : FrameThreads.Whole c.layout.eh
  first : layout.eh.base.val = 0

/-- `.eh_frame` is in the program and in the file. -/
structure Loose (o : Sections) (a : Addresses) (fr : Out) : Prop where
  sections : ∃ i, o.frames = [i] ∧ a.outputs[i]? = some fr
  stored : fr.sh_type.val ≠ 8
  loaded : fr.flags.val &&& 2 ≠ 0
  load : ∃ h ∈ a.loads, Carries fr h

/-- Stage 88 calls `write_eh_frame` for this link. -/
structure Shipped (s : Stages ρ) (p : BaldStage.Program ρ) (o : Sections) (a : Addresses) (fr : Out)
    (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (preserve : Bool)
    (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  records : fr.addr = osec.addr ∧ fr.offset.val = place osec ∧ fr.size = osec.size
  settled : ∀ out : Image, a.finish ≤ (bytes out).length → Settled par cache out files layout osec c
  calls : FrameShipped.Calls_ (σ := σ) s p o a par cache preserve files layout

/-- The distances from the records `ps` at address `frames` to their functions. -/
def reached (frames : Nat) (ps : List Piece) : List FrameClaims.Distance :=
  (pieceRows frames (spots 0 ps)).map fun r => ⟨r.span.start,r.fde+8⟩

theorem fits_iff (frames : Nat) (ps : List Piece) : (∀ r ∈ reached frames ps, r.Fits) ↔ ∀ s ∈ spots 0 ps, FrameWriteRun.Reaches frames s.1 s.2 := by
  constructor
  · intro fits ⟨off,p⟩ hs
    cases p with
    | cie _ => trivial
    | fde c origin live =>
      have hq : (⟨live.span,frames+off⟩ : LinkObjects.Unwind.Row) ∈ pieceRows frames (spots 0 ps) := List.mem_filterMap.mpr ⟨_,hs,rfl⟩
      exact fits ⟨live.span.start,frames+off+8⟩ (List.mem_map.mpr ⟨_,hq,rfl⟩)
  · intro reach r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨off,p⟩,hs,row⟩ := List.mem_filterMap.mp hq
    have := reach _ hs
    cases p with
    | cie _ => cases row
    | fde _ _ _ => cases row; exact this

/-- **Without an index, the file changes only where the records go, and the link succeeds exactly if they reach their functions.** -/
theorem written {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)} {ps : List Piece}
    (settled : Settled par cache out files layout osec c)
    (places : c.layout.eh.frags.val.map (fun f => (f.out_off.val,f.len.val)) = (spots 0 ps).map (fun s => (s.1,s.2.size)))
    (sources : ∀ (i off : Nat) f p, c.layout.eh.frags.val[i]? = some f → (spots 0 ps)[i]? = some (off,p) → FrameWriteRun.Source c f p)
    (sum : layout.eh.size.val = (ps.map Piece.size).sum+4) :
    ((∀ r ∈ reached osec.addr.val ps, r.Fits) → ∃ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) ∧
    ∀ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image) →
      (∀ r ∈ reached osec.addr.val ps, r.Fits) ∧ (bytes image).length = (bytes out).length ∧
      (∃ body, FrameImage.Placed osec.addr.val 0 ps body ∧ body.length = (ps.map Piece.size).sum ∧
        ∀ i x, body[i]? = some x → (bytes image)[place osec+i]? = some x) ∧
      ∀ i, (i < place osec ∨ place osec+layout.eh.size.val ≤ i) → (bytes image)[i]? = (bytes out)[i]? := by
  obtain ⟨room,alone,same,linked,shared,fixed,whole,first⟩ := settled
  obtain ⟨old,back,len,_,put,_,goes,came⟩ := steps (par := par) (preserve := preserve) (files := files) room alone
  have ctx : c.osec.addr.val+c.layout.eh.base.val = osec.addr.val := by rw [same.addr,same.base]; exact by simp [first]
  obtain ⟨r,body,run,size,far,good⟩ := FrameThreadPlaces.threads_exact linked shared par fixed whole rfl ps places sources false preserve old
    (by omega) (by rw [same.size]; exact len.symm)
  rw [ctx] at far good
  have inside := room.inside
  have file := room.file
  have each := fits_iff osec.addr.val ps
  constructor
  · intro fits
    cases r with
    | Err e => obtain ⟨s,hs,no⟩ := far e rfl; exact absurd (each.mp fits s hs) no
    | Ok w =>
      obtain ⟨slots,run⟩ := same.records.mpr ⟨w.2,run⟩
      exact ⟨_,goes _ _ run⟩
  · intro image ran
    obtain ⟨w,body',h,rfl⟩ := came image ran
    obtain ⟨slots,h⟩ := same.records.mp ⟨w.2,h⟩
    have := h.symm.trans run
    simp only [ok.injEq,Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    obtain ⟨placed,_,reach,_⟩ := good _ _ rfl
    have fits_ : place osec+layout.eh.base.val+body'.val.length ≤ (bytes out).length := by omega
    have at_ := FrameSections.stored_at (bytes out) body'.val (place osec+layout.eh.base.val)
    rw [← put,first,Nat.add_zero] at at_
    refine ⟨each.mpr reach,by rw [put]; simp,⟨_,placed,by rw [List.length_take]; omega,fun i x hx => ?_⟩,fun i o_ => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.mp hx).1
      rw [List.length_take] at lt
      rw [List.getElem?_take_of_lt (by omega)] at hx
      rw [at_ _ (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,hx]
    · rw [at_ _ (by omega),ite_eq_right (by omega)]

/-- An input of a link with a live function has unwind records. -/
theorem unwinds {d : Demand} {x : Audit.Input} (mode : d.mode = .runtime) (ready : Audit.prepare d.request = .ok x) (some_ : x.records ≠ []) :
    Equivalence.Unwinds d := by
  unfold Audit.prepare at ready
  obtain ⟨⟨j,files⟩,input,ready⟩ := FrameCells.ok_bind ready
  unfold Runtime.input at input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨ms,group,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨j',parsed,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at input
  obtain ⟨rfl,rfl⟩ := input
  unfold LinkObjects.parseWith at parsed
  obtain ⟨⟨i,ps,a⟩,decoded,chosen⟩ := FrameCells.ok_bind parsed
  have sub := (LinkReference.Targets.chosen chosen).parts
  have reading : d.reading = .runtime := by unfold Equivalence.Demand.reading; rw [mode]
  refine ⟨ms,i,ps,a,by rw [reading]; exact group,by rw [reading]; exact decoded,?_⟩
  by_contra none_
  dsimp only at ready
  have empty : j'.parts.filter (·.block.unwind) = [] := by
    refine List.filter_eq_nil_iff.mpr fun p hp u => none_ ⟨p,?_,u⟩
    exact sub.subset hp
  split at ready
  all_goals
    obtain ⟨_,_,ready⟩ := FrameCells.ok_bind ready
    obtain ⟨rss,read,ready⟩ := FrameCells.ok_bind ready
    simp only [pure,Except.pure,Except.ok.injEq] at ready
    subst ready
    simp only [List.partition_eq_filter_filter,empty,List.mapM_nil,pure,Except.pure,Except.ok.injEq] at read
    subst read
    exact some_ rfl

variable {s : Stages ρ} {files : CoreLink.Files} {args : List String} {d : Demand} {raw : List ByteArray} {m : Match} {p : BaldStage.Program ρ}
  {sizes : List Nat} {o : Sections} {a : Addresses} {t : Target} {g : Plan}

/-- **`Writer` for a link without an index, from what the collector returned.** `x.records` are the records of the functions that the link keeps. -/
theorem headless {xs} (placed : Placed s files args d xs raw m p sizes o a t g) {x : Audit.Input} (job : t.job = x.job) (code : Audit.InCode x)
    (unasked : d.index = false) (used : Equivalence.Unwinds d) {fr : Out} (loose : Loose o a fr) (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    {par cache preserve inputs layout osec} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (ship : Shipped (σ := σ) s p o a fr par cache preserve inputs layout osec c)
    {link parts id fs} (got : FrameShipped.Collected x (g.layout a t) layout c link parts id fs) : Nonempty (FrameClaims.Writer s d p o a t g) := by
  have function_ := FrameShipped.functions placed job code solid
  obtain ⟨⟨addr,off,size⟩,settled,calls⟩ := ship
  obtain ⟨i,frames,at_⟩ := loose.sections
  obtain ⟨h,hm,cs⟩ := loose.load
  have up := (cs.stored loose.stored).1
  have start := cs.start
  have ok_ := placed.addressed.segments h hm
  have wide := ok_.room; have low := ok_.low
  obtain ⟨out0,set0⟩ : ∃ out : Image, Settled par cache out inputs layout osec c := by
    obtain ⟨out,isOut,_⟩ := calls.each_ ⟨Array.replicate a.finish 0⟩ (by simp [ByteArray.size]) (by simpa [ByteArray.size] using calls.fits)
    exact ⟨out,settled out (by rw [← isOut.1]; simp [ByteArray.size])⟩
  have inside := set0.room.inside
  have first := set0.first
  have small := got.small
  have sum := got.sum
  have base : c.osec.addr.val+c.layout.eh.base.val = fr.addr.val := by
    rw [set0.same.addr,set0.same.base,addr]; simpa using first
  obtain ⟨places,sources⟩ := FrameServed.found got.serves got.shown got.carried (by omega) (by rw [base]; rw [size] at up; omega) fun u hu => (function_ u hu).2
  have distances (r) (hr : r ∈ reached fr.addr.val (FrameRecords.pieces (g.layout a t) x.records)) : FrameLoaded.Within a t g r.dest ∧ FrameLoaded.Within a t g r.base := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨off,z⟩,hz,is⟩ := List.mem_filterMap.mp hq
    obtain ⟨k,hk⟩ := List.getElem?_of_mem hz
    have last := FrameThreadPlaces.spots_end _ 0 k off z hk
    rcases List.mem_cons.mp hz with e | hz
    · cases e; cases is
    · obtain ⟨u,mu,rfl⟩ := FrameRecords.spots_fde _ _ _ _ _ hz
      cases is
      simp only [FrameImage.Piece.size] at last
      rw [size] at up
      exact ⟨(function_ u mu).1,.load hm (by simp only; omega) (by simp only; omega)⟩
  refine ⟨⟨reached fr.addr.val (FrameRecords.pieces (g.layout a t) x.records),distances,fun _ => .inr used,fun old new big _ ran => ?_,fun old big few reach => ?_,
    fun _ _ asked => ?_,fun _ _ asked => ?_,fun _ _ asked => ?_⟩⟩
  · obtain ⟨out,isOut,goes,_⟩ := calls.each_ old big (calls.most ran)
    obtain ⟨image,run,isImage⟩ := goes new ran
    obtain ⟨fits,same,_,others⟩ := (written (ps := FrameRecords.pieces (g.layout a t) x.records) (settled out (isOut.1 ▸ big)) places sources sum).2 image run
    have same : new.size = old.size := by rw [isImage.1,isOut.1,same]
    refine ⟨.next (lo := fr.offset.val) (hi := fr.offset.val+layout.eh.size.val) ⟨i,by simp [frames],fr,at_,loose.stored,loose.loaded,Nat.le_refl _,by rw [size]; omega⟩
      ⟨same,fun k out_ => isImage.same isOut same (others k (by omega))⟩ (.done _),addr ▸ fits⟩
  · obtain ⟨out,isOut,_,back⟩ := calls.each_ old big few
    exact back ((written (settled out (isOut.1 ▸ big)) places sources sum).1 (addr ▸ reach))
  all_goals exact absurd (unasked.symm.trans asked) Bool.false_ne_true

/-- **`Writer` for a link in runtime mode without an index**, from the collector's records (`FrameJoined.collector`). -/
theorem unindexed {xs} (placed : Placed s files args d xs raw m p sizes o a t g) {x : Audit.Input} (runtime : t.runtime = some x) (some_ : x.records ≠ [])
    (unasked : d.index = false) {fr : Out} (loose : Loose o a fr) (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    {par cache preserve inputs layout osec} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (ship : Shipped (σ := σ) s p o a fr par cache preserve inputs layout osec c)
    {link parts id fs} (got : FrameShipped.Collected x (g.layout a t) layout c link parts id fs) : Nonempty (FrameClaims.Writer s d p o a t g) := by
  obtain ⟨job,code,_⟩ := FrameApart.linked placed.understood.asks placed.linked runtime placed.planned.knows.selects
  refine headless placed job code unasked ?_ loose solid ship got
  cases placed.planned.knows.selects with
  | ordinary => cases runtime
  | runtime mode ready => cases runtime; exact unwinds mode ready some_

/-- **`Writer` for a link without an index whose unwind sections hold no live record, only end marks.** The section then gets four zeros. -/
theorem marked (unasked : d.index = false) (used : Equivalence.Unwinds d)
    {fr : Out} (loose : Loose o a fr) {par cache preserve inputs layout osec} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (ship : Shipped (σ := σ) s p o a fr par cache preserve inputs layout osec c) (none_ : c.layout.eh.frags.val = []) (four : layout.eh.size.val = 4) :
    Nonempty (FrameClaims.Writer s d p o a t g) := by
  obtain ⟨⟨addr,off,size⟩,settled,calls⟩ := ship
  obtain ⟨i,frames,at_⟩ := loose.sections
  have result (out : Image) (big : a.finish ≤ (bytes out).length) := written (ps := []) (preserve := preserve) (settled out big)
    (by simp [none_,spots]) (fun i off f p h => by simp [none_] at h) (by simpa using four)
  refine ⟨⟨[],by simp,fun _ => .inr used,fun old new big _ ran => ?_,fun old big few _ => ?_,fun _ _ asked => ?_,fun _ _ asked => ?_,fun _ _ asked => ?_⟩⟩
  · obtain ⟨out,isOut,goes,_⟩ := calls.each_ old big (calls.most ran)
    obtain ⟨image,run,isImage⟩ := goes new ran
    have inside := (settled out (isOut.1 ▸ big)).room.inside
    obtain ⟨_,same,_,others⟩ := (result out (isOut.1 ▸ big)).2 image run
    have same : new.size = old.size := by rw [isImage.1,isOut.1,same]
    exact ⟨.next (lo := fr.offset.val) (hi := fr.offset.val+layout.eh.size.val) ⟨i,by simp [frames],fr,at_,loose.stored,loose.loaded,Nat.le_refl _,by rw [size]; omega⟩
      ⟨same,fun k out_ => isImage.same isOut same (others k (by omega))⟩ (.done _),by simp⟩
  · obtain ⟨out,isOut,_,back⟩ := calls.each_ old big few
    exact back ((result out (isOut.1 ▸ big)).1 (by simp [reached,spots,pieceRows]))
  all_goals exact absurd (unasked.symm.trans asked) Bool.false_ne_true

#print axioms steps
#print axioms marked
#print axioms unindexed
#print axioms headless
#print axioms written
#print axioms unwinds
end FrameHeadless
