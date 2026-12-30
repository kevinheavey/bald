import FrameSections

/-! `write_eh_frame` succeeds if the records and their table can be written. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FrameSections
namespace FrameComplete
variable {σ : Type} [Foreign σ] [Calls σ]

theorem size_ok (rows : Std.Usize) (small : 12+8*rows.val ≤ Std.Usize.max) : ∃ n, eh_header_size rows .Narrow = ok (.Ok n) := by
  have big : 64 ≤ Std.Usize.max := by scalar_tac
  unfold eh_header_size
  have four : (Aeneas.Std.Discriminant.read_discriminant HeaderFormat.Narrow).val = 4 := by
    simp [Aeneas.Std.Discriminant.read_discriminant,HeaderFormat.read_discriminant]
  have small_ : (4 : Int) % 2 ^ System.Platform.numBits = 4 := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> rfl
  obtain ⟨width,hw,width_⟩ : ∃ w : Std.Usize, w = IScalar.hcast .Usize (Aeneas.Std.Discriminant.read_discriminant HeaderFormat.Narrow) ∧ w.val = 4 :=
    ⟨_,rfl,by simp only [IScalar.hcast_val_eq,UScalarTy.numBits,four,small_]; rfl⟩
  obtain ⟨two,run2,wrap2,two_⟩ := Straight.timesSize 2#usize width (by change 2*width.val ≤ _; omega)
  obtain ⟨more,run8,wrap8,more_⟩ := Straight.plusSize 8#usize width (by change 8+width.val ≤ _; omega)
  obtain ⟨p,hp,p_⟩ : ∃ p, Std.Usize.checked_mul rows two = some p ∧ p.val = rows.val*two.val := by
    have spec := Std.Usize.checked_mul_bv_spec rows two
    cases e : Std.Usize.checked_mul rows two with
    | none => rw [e] at spec; have : Std.Usize.max < rows.val*two.val := spec; rw [two_,width_] at this; simp at this; omega
    | some m => rw [e] at spec; exact ⟨m,rfl,spec.2.1⟩
  obtain ⟨n,hn⟩ : ∃ n, Std.Usize.checked_add p more = some n := by
    have spec := Std.Usize.checked_add_bv_spec p more
    cases e : Std.Usize.checked_add p more with
    | none => rw [e] at spec; have : Std.Usize.max < p.val+more.val := spec; rw [p_,two_,more_,width_] at this; simp at this; omega
    | some m => exact ⟨m,rfl⟩
  have both := And.intro (And.intro (And.intro run2 wrap2) (And.intro run8 wrap8)) @pure_
  refine ⟨n,?_⟩
  simp only [both,← hw,bind_ok,hp,core.option.Option.and_then,eh_header_size.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,hn,
    core.option.Option.ok_or_else]

theorem tail_ok {out : Image} {start rows reserved : Std.Usize} (fits : start.val+(12+8*reserved.val) ≤ (bytes out).length) (few : rows.val ≤ reserved.val) :
    ∃ stop image, clear_header_tail out start rows reserved .Narrow = ok (.Ok stop,image) := by
  have small := out.bytes.ptr.property
  simp only [bytes] at fits
  obtain ⟨n,hn⟩ := size_ok rows (by omega)
  obtain ⟨m,hm⟩ := size_ok reserved (by omega)
  have n_ := table_size hn
  have m_ := table_size hm
  have sum (x : Std.Usize) (h : start.val+x.val ≤ Std.Usize.max) : ∃ y, Std.Usize.checked_add start x = some y := by
    have spec := Std.Usize.checked_add_bv_spec start x
    cases e : Std.Usize.checked_add start x with
    | none => rw [e] at spec; have : Std.Usize.max < start.val+x.val := spec; omega
    | some m => exact ⟨m,rfl⟩
  obtain ⟨a,ha⟩ := sum n (by omega)
  obtain ⟨b,hb⟩ := sum m (by omega)
  have a_ := sum_exact ha
  have b_ := sum_exact hb
  obtain ⟨s,back,lend,_,_⟩ := lent out a b (by omega) (by simp only [bytes]; omega)
  obtain ⟨z,fill,_,_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
  unfold clear_header_tail
  simp only [same,hn,hm,ha,hb,lift,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or_else,lend,uncurry_apply_pair,
    core.option.Option.ok_or_else_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,fill]
  exact ⟨_,_,rfl⟩

theorem index_ok {par : bald_par.Par} {out : Image} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)}
    {table : Slice (Std.U64 × Std.U64)} (narrow : layout.eh.wide_hdr = false) (arch : layout.arch = .X86_64) (high : osec.addr.val+layout.eh.base.val ≤ Std.U64.max)
    (fits : place hdr+(12+8*layout.eh.fde_count.val) ≤ (bytes out).length) (few : table.val.length ≤ layout.eh.fde_count.val) (short : table.val.length ≤ Std.U32.max)
    (header : ∀ (old : Slice Std.U8) (frames : Std.U64) (count : Std.U32), old.val.length = 12+8*table.val.length → frames.val = osec.addr.val+layout.eh.base.val →
      count.val = table.val.length → ∃ index, bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old hdr.addr frames table count = ok (.Ok (),index)) :
    ∃ image, write_index par out layout osec hdr table = ok (.Ok (),image) := by
  have small := out.bytes.ptr.property
  obtain ⟨start,conv,start_⟩ := fits_size hdr.offset (by unfold place at fits; simp only [bytes] at fits; omega)
  have start_ : start.val = place hdr := start_
  have lenT : (Slice.len table).val = table.val.length := by simp [Slice.len]
  obtain ⟨stop,mid,h2⟩ := tail_ok (out := out) (start := start) (rows := Slice.len table) (reserved := layout.eh.fde_count) (by rw [start_]; exact fits) (by rw [lenT]; exact few)
  obtain ⟨stop_,_,mid_⟩ := tail (by rw [start_]; exact fits) h2
  rw [lenT] at stop_ mid_
  have size : (bytes mid).length = (bytes out).length := by rw [mid_]; simp
  obtain ⟨old,back,lend,slice,_⟩ := lent mid start stop (by omega) (by rw [size]; omega)
  have lenO : old.val.length = 12+8*table.val.length := by rw [slice,List.slice_length]; omega
  obtain ⟨frames,add,wrap,frames_⟩ := Straight.plus64 osec.addr layout.eh.base high
  obtain ⟨c,hc,good,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len table))
  rw [lenT] at good
  obtain ⟨count,rfl,count_⟩ := good short
  obtain ⟨index,h7⟩ := header old frames count lenO frames_ count_
  have wide : bald_elf_types.Arch.is_32bit layout.arch = ok false := by rw [arch]; simp [bald_elf_types.Arch.is_32bit]
  have big_ : bald_elf_types.Arch.big_endian layout.arch = ok false := by rw [arch]; simp [bald_elf_types.Arch.big_endian]
  have both := And.intro (And.intro add wrap) @pure_
  unfold write_index
  simp only [same,narrow,Bool.false_eq_true,ite_false,bind_ok,Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,conv,
    core.result.Result.map_err_ok,core.result.Result.Insts.CoreOpsTry.branch,h2,uncurry_apply_pair,lend,core.option.Option.ok_or_else_mut,
    core.result.Result.Insts.CoreOpsTry.branch_mut,both,hc,big_,wide,ite_self,h7]
  exact ⟨_,rfl⟩

/-- **Nothing but its callees stops `write_eh_frame`**, if the file has room. `bald_plt_unwind.write` adds the records for the PLT, which a link may have. -/
theorem completes {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} (room : Space out layout osec hdr)
    (alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false)
    (records : ∀ old : Slice Std.U8, old.val.length = layout.eh.size.val → ∃ rows slots body,
      bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } true preserve old = ok (.Ok (rows,slots),body) ∧
      ∀ first : Image, (bytes first).length = (bytes out).length → ∃ mid all, bald_plt_unwind.write first layout.eh osec layout.outsecs rows = ok (.Ok (),mid,all) ∧
      (bytes mid).length = (bytes out).length ∧ ∃ table, Sorted par layout all table ∧ table.val.length ≤ layout.eh.fde_count.val ∧ table.val.length ≤ Std.U32.max ∧
      ∀ (old : Slice Std.U8) (frames : Std.U64) (count : Std.U32), old.val.length = 12+8*table.val.length → frames.val = osec.addr.val+layout.eh.base.val →
        count.val = table.val.length → ∃ index, bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old hdr.addr frames table.deref count = ok (.Ok (),index)) :
    ∃ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image) := by
  obtain ⟨frame,head,secs,at_,hdr_⟩ := room.sections
  obtain ⟨cr,read,quiet⟩ := alone
  have small := out.bytes.ptr.property
  have inside := room.inside
  have file := room.file
  have high := room.high
  have there : ¬ osec.size = 0#u64 := fun h => room.some_ (by rw [h]; simp)
  have nob (o : bald_layout_merge_types.OutputSection (σ := σ)) (h : o.sh_type.val ≠ 8) : bald_layout_merge_types.OutputSection.is_nobits o = ok false := by
    unfold bald_layout_merge_types.OutputSection.is_nobits
    rw [decide_eq_false (fun e => h (by rw [e]; simp [bald_elf_types.SHT_NOBITS]))]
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
    have c : start ≤ stop ∧ stop.val ≤ out.bytes.ptr.length := ⟨by scalar_tac,by have := file.1; simp only [bytes] at this; change _ ≤ out.bytes.ptr.val.length; omega⟩
    rw [ite_eq_left c]
  obtain ⟨frames,add',wrap',frames_⟩ := Straight.plus64 osec.addr layout.eh.base (by omega)
  obtain ⟨last,go',_⟩ : ∃ m, Std.U64.checked_add frames layout.eh.size = some m ∧ m.val = frames.val+layout.eh.size.val := by
    have spec := Std.U64.checked_add_bv_spec frames layout.eh.size
    cases e : Std.U64.checked_add frames layout.eh.size with
    | none => rw [e] at spec; have : Std.U64.max < frames.val+layout.eh.size.val := spec; omega
    | some m => rw [e] at spec; exact ⟨m,rfl,spec.2.1⟩
  obtain ⟨old,back,lend,slice,put⟩ := lent_at out start stop (by omega) (by omega)
  have both := And.intro (And.intro (And.intro add wrap) (And.intro add' wrap')) @pure_
  obtain ⟨rows,slots,body,h1,plans⟩ := records old (by rw [slice,List.slice_length]; omega)
  obtain ⟨mid,all,h0,len,table,⟨sorted,h2,h4⟩,few,short,header⟩ := plans (back body) (by rw [put]; simp)
  have deref_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
  obtain ⟨image,want⟩ := index_ok (par := par) (out := mid) (table := table.deref) room.narrow room.arch (by omega : osec.addr.val+layout.eh.base.val ≤ Std.U64.max)
    (by rw [len]; exact file.2) (by rw [deref_]; exact few) (by rw [deref_]; exact short) (by rw [deref_]; exact header)
  refine ⟨image,?_⟩
  unfold write_eh_frame
  simp only [same,secs,at_,bind_ok,nob osec room.stored.1,Bool.false_eq_true,ite_false,there,enough,both,
    bald_address_domains.FileOffset.Insts.CoreOpsArithAddU64FileOffset.add,Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,conv,conv',
    core.result.Result.map_err_ok,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or_else,go,go',got,read,quiet,lend,uncurry_apply_pair,
    core.option.Option.is_some,Option.isSome_some,h1]
  simp only [bind_ok,uncurry_apply_pair,h0,hdr_,nob hdr room.stored.2,Bool.false_eq_true,ite_false,h2]
  rcases room.table with e | e <;> rw [e] at h4 ⊢ <;> simp only at h4 <;>
    simp only [bald_eh_frame_policy.Table.Insts.CoreCmpPartialEqTable.eq,Aeneas.Std.Discriminant.read_discriminant,bald_eh_frame_policy.Table.read_discriminant,bind_ok] <;>
    simp [h4,want]

/-- A link without records for a PLT. -/
theorem complete {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} (room : Room out layout osec hdr)
    (alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false)
    (records : ∀ old : Slice Std.U8, old.val.length = layout.eh.size.val → ∃ rows slots body,
      bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } true preserve old = ok (.Ok (rows,slots),body) ∧
      ∃ table, Sorted par layout rows table ∧ table.val.length ≤ layout.eh.fde_count.val ∧ table.val.length ≤ Std.U32.max ∧
      ∀ (old : Slice Std.U8) (frames : Std.U64) (count : Std.U32), old.val.length = 12+8*table.val.length → frames.val = osec.addr.val+layout.eh.base.val →
        count.val = table.val.length → ∃ index, bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old hdr.addr frames table.deref count = ok (.Ok (),index)) :
    ∃ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image) :=
  completes room.space alone fun old len => by
    obtain ⟨rows,slots,body,ran,rest⟩ := records old len
    exact ⟨rows,slots,body,ran,fun first same => ⟨first,rows,no_plan room.alone _ _ _,same,rest⟩⟩

#print axioms completes
#print axioms complete
end FrameComplete
