import OutputApplyEh
import LoopRounds
import Straight

/-! What `write_eh_frame` changes in the file, for x86-64: the records' part of `.eh_frame` and the search table. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
namespace FrameSections
variable {σ : Type} [Foreign σ] [Calls σ]

theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

/-- Without overflow checks, the translation lifts the wrapped result. -/
theorem pure_ {α : Type} (x : α) : lift x = ok x := rfl

abbrev Image := bald_parallel_write.image.ImageMut
/-- The bytes of the file. -/
abbrev bytes (out : Image) : List Std.U8 := out.bytes.ptr.val

/-- The marker of a borrow has no content. -/
theorem same (out : Image) : ({ bytes := { ptr := out.bytes.ptr, len := out.bytes.len, borrow := () } } : Image) = out := rfl

/-- Borrowing a range lends its bytes, and gives back the image with them replaced. -/
theorem lent (out : Image) (a b : Std.Usize) (le : a.val ≤ b.val) (fits : b.val ≤ (bytes out).length) :
    ∃ (s : Slice Std.U8) (back : Option (Slice Std.U8) → Image),
      bald_parallel_write.image.ImageMut.get_mut out { start := a, «end» := b } = ok (some s,back) ∧ s.val = (bytes out).slice a.val b.val ∧
      ∀ x : Slice Std.U8, x.val.length = b.val-a.val → bytes (back (some x)) = (bytes out).setSlice! a.val x.val := by
  unfold bald_parallel_write.image.ImageMut.get_mut core.slice.index.SliceIndexRangeUsizeSlice.get_mut
  have c : a ≤ b ∧ b.val ≤ out.bytes.ptr.length := ⟨by scalar_tac,fits⟩
  rw [ite_eq_left c]
  simp only [bind_ok,uncurry_apply_pair]
  refine ⟨_,_,rfl,by simp,fun x h => ?_⟩
  have h' : x.length = b.val-a.val := h
  simp only [h',_root_.dite_true]
  exact Slice.from_val _ _

/-- The same for `out[a..b]`. -/
theorem lent_at (out : Image) (a b : Std.Usize) (le : a.val ≤ b.val) (fits : b.val ≤ (bytes out).length) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Image),
      bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut out { start := a, «end» := b } = ok (s,back) ∧
      s.val = (bytes out).slice a.val b.val ∧ ∀ x : Slice Std.U8, bytes (back x) = (bytes out).setSlice! a.val x.val := by
  unfold bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  have c : a ≤ b ∧ b.val ≤ out.bytes.ptr.length := ⟨by scalar_tac,fits⟩
  rw [ite_eq_left c]
  simp only [bind_ok,uncurry_apply_pair]
  exact ⟨_,_,rfl,by simp,fun x => Slice.from_val _ _⟩

/-- `?` passes the error on. -/
theorem residual {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  exact Aeneas.Std.bind_ok _ _

theorem wanted {T E F : Type} {f : core.ops.function.FnOnce F Unit E} {o : Option T} {x : F} {r : core.result.Result T E}
    (h : core.option.Option.ok_or_else f o x = ok r) : (∃ v, o = some v ∧ r = .Ok v) ∨ ∃ e, r = .Err e := by
  cases o with
  | some v => simp only [core.option.Option.ok_or_else,ok.injEq] at h; exact .inl ⟨v,rfl,h.symm⟩
  | none =>
    obtain ⟨e,_,h⟩ := unbind h
    simp only [ok.injEq] at h; exact .inr ⟨e,h.symm⟩

theorem sum_exact {a b c : Std.Usize} (h : Std.Usize.checked_add a b = some c) : c.val = a.val + b.val := by
  have := Std.Usize.checked_add_bv_spec a b
  rw [h] at this; exact this.2.1
theorem product_exact {a b c : Std.Usize} (h : Std.Usize.checked_mul a b = some c) : c.val = a.val * b.val := by
  have := Std.Usize.checked_mul_bv_spec a b
  rw [h] at this; exact this.2.1

/-- The size of a table with 4-byte columns. -/
theorem table_size {rows n : Std.Usize} (ran : eh_header_size rows .Narrow = ok (.Ok n)) : n.val = 12+8*rows.val := by
  unfold eh_header_size at ran
  obtain ⟨width,hw,ran⟩ := unbind ran
  have width_ : width.val = 4 := by
    simp only [lift,ok.injEq] at hw
    subst hw
    have small : (4 : Int) % 2 ^ System.Platform.numBits = 4 := by
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> rfl
    have four : (Aeneas.Std.Discriminant.read_discriminant HeaderFormat.Narrow).val = 4 := by
      simp [Aeneas.Std.Discriminant.read_discriminant,HeaderFormat.read_discriminant]
    simp only [IScalar.hcast_val_eq,UScalarTy.numBits,four,small]
    rfl
  obtain ⟨two,ht,ran⟩ := unbind ran
  have two_ : two.val = 2*width.val := by
    obtain ⟨v,run,wrap,is⟩ := Straight.timesSize 2#usize width (by scalar_tac)
    have both := And.intro (And.intro run wrap) @pure_
    simp only [both,ok.injEq] at ht
    subst ht; simpa using is
  obtain ⟨o,ho,ran⟩ := unbind ran
  simp only [lift,ok.injEq] at ho
  obtain ⟨o',ho',ran⟩ := unbind ran
  rcases wanted ran with ⟨v,rfl,h⟩ | ⟨e,h⟩
  · cases h
    cases o with
    | none => simp [core.option.Option.and_then] at ho'
    | some a =>
      have ha := product_exact ho
      simp only [core.option.Option.and_then,
        eh_header_size.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once] at ho'
      obtain ⟨c,hc,ho'⟩ := unbind ho'
      have hc_ : c.val = 8+width.val := by
        obtain ⟨v,run,wrap,is⟩ := Straight.plusSize 8#usize width (by scalar_tac)
        have both := And.intro (And.intro run wrap) @pure_
        simp only [both,ok.injEq] at hc
        subst hc; simpa using is
      simp only [ok.injEq] at ho'
      have := sum_exact ho'
      rw [this,ha,two_,hc_,width_]; omega
  · cases h

/-- The rows that are reserved but not used become zero. -/
theorem tail {out image : Image} {start rows reserved stop : Std.Usize} (fits : start.val+(12+8*reserved.val) ≤ (bytes out).length)
    (ran : clear_header_tail out start rows reserved .Narrow = ok (.Ok stop,image)) :
    stop.val = start.val+(12+8*rows.val) ∧ rows.val ≤ reserved.val ∧
      bytes image = (bytes out).setSlice! stop.val (List.replicate (8*(reserved.val-rows.val)) 0#u8) := by
  unfold clear_header_tail at ran
  simp only [same] at ran
  obtain ⟨n,hn,ran⟩ := unbind ran
  cases n with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,residual] at ran
  | Ok n =>
  have n_ := table_size hn
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at ran
  obtain ⟨r1,h1,ran⟩ := unbind ran
  rcases wanted h1 with ⟨a,sum,rfl⟩ | ⟨e,rfl⟩
  case inr => simp [residual] at ran
  have a_ := sum_exact sum
  simp only [bind_ok] at ran
  obtain ⟨m,hm,ran⟩ := unbind ran
  cases m with
  | Err e => simp [residual] at ran
  | Ok m =>
  have m_ := table_size hm
  simp only [bind_ok] at ran
  obtain ⟨r3,h3,ran⟩ := unbind ran
  rcases wanted h3 with ⟨b,sum3,rfl⟩ | ⟨e,rfl⟩
  case inr => simp [residual] at ran
  have b_ := sum_exact sum3
  simp only [bind_ok] at ran
  by_cases few : rows.val ≤ reserved.val
  · obtain ⟨s,back,lend,slice,put⟩ := lent out a b (by omega) (by omega)
    simp only [lend,bind_ok,uncurry_apply_pair,core.option.Option.ok_or_else_mut,core.result.Result.Insts.CoreOpsTry.branch_mut] at ran
    obtain ⟨z,fill,_,isZ⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
    have len : s.length = 8*(reserved.val-rows.val) := by
      change s.val.length = _
      rw [slice,List.slice_length]; omega
    simp only [fill,bind_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at ran
    obtain ⟨rfl,rfl⟩ := ran
    refine ⟨by omega,few,?_⟩
    rw [put z (by rw [isZ,List.length_replicate,len]; omega),isZ,len]
  · exfalso
    unfold bald_parallel_write.image.ImageMut.get_mut core.slice.index.SliceIndexRangeUsizeSlice.get_mut at ran
    rw [ite_eq_right (by simp only [not_and]; intro h; exfalso; scalar_tac)] at ran
    simp only [bind_ok,uncurry_apply_pair,core.option.Option.ok_or_else_mut] at ran
    obtain ⟨⟨r4,back⟩,h4,ran⟩ := unbind ran
    obtain ⟨e,_,h4⟩ := unbind h4
    simp only [ok.injEq,Prod.mk.injEq] at h4
    obtain ⟨rfl,_⟩ := h4
    simp [core.result.Result.Insts.CoreOpsTry.branch_mut,residual] at ran

/-- A number that fits an address of this machine. -/
theorem fits_size (x : Std.U64) (h : x.val ≤ Std.Usize.max) :
    ∃ y : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Ok y) ∧ y.val = x.val := by
  obtain ⟨r,run,good,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x)
  obtain ⟨y,rfl,is⟩ := good h
  exact ⟨y,run,is⟩

/-- Where a section starts in the file. -/
def place (o : bald_layout_merge_types.OutputSection (σ := σ)) : Nat := UScalar.val (ty := .U64) o.offset

/-- **The search table**: what `bald_eh_frame_hdr::write` makes of the rows, then zeros up to the end of the reserved rows. -/
theorem index_written {par : bald_par.Par} {out image : Image} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)}
    {table : Slice (Std.U64 × Std.U64)} (narrow : layout.eh.wide_hdr = false) (arch : layout.arch = .X86_64) (high : osec.addr.val+layout.eh.base.val ≤ Std.U64.max)
    (fits : place hdr+(12+8*layout.eh.fde_count.val) ≤ (bytes out).length) (ran : write_index par out layout osec hdr table = ok (.Ok (),image)) :
    ∃ (old index : Slice Std.U8) (frames : Std.U64) (count : Std.U32), frames.val = osec.addr.val+layout.eh.base.val ∧ count.val = table.val.length ∧
      old.val.length = 12+8*table.val.length ∧ table.val.length ≤ layout.eh.fde_count.val ∧
      bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old hdr.addr frames table count = ok (.Ok (),index) ∧ (index.val.length = old.val.length →
        bytes image = ((bytes out).setSlice! (place hdr+(12+8*table.val.length)) (List.replicate (8*(layout.eh.fde_count.val-table.val.length)) 0#u8)).setSlice! (place hdr) index.val) := by
  have small := out.bytes.ptr.property
  unfold write_index at ran
  obtain ⟨start,conv,start_⟩ := fits_size hdr.offset (by unfold place at fits; simp only [bytes] at fits; omega)
  have start_ : start.val = place hdr := start_
  simp only [same,narrow,Bool.false_eq_true,ite_false,bind_ok,Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,conv,
    core.result.Result.map_err_ok,core.result.Result.Insts.CoreOpsTry.branch] at ran
  obtain ⟨⟨r2,mid⟩,h2,ran⟩ := unbind ran
  cases r2 with
  | Err e => simp [residual] at ran
  | Ok stop =>
  have lenT : (Slice.len table).val = table.val.length := by simp [Slice.len]
  obtain ⟨stop_,few,mid_⟩ := tail (by rw [start_]; exact fits) h2
  rw [lenT] at stop_ few mid_
  have size : (bytes mid).length = (bytes out).length := by rw [mid_]; simp
  obtain ⟨old,back,lend,slice,put⟩ := lent mid start stop (by omega) (by rw [size]; omega)
  have lenO : old.val.length = 12+8*table.val.length := by rw [slice,List.slice_length]; omega
  obtain ⟨frames,add,wrap,frames_⟩ := Straight.plus64 osec.addr layout.eh.base high
  have both := And.intro (And.intro add wrap) @pure_
  simp only [bind_ok,uncurry_apply_pair,lend,core.option.Option.ok_or_else_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,both] at ran
  obtain ⟨c,hc,good,bad⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len table))
  rw [lenT] at good bad
  by_cases big : Std.U32.max < table.val.length
  · obtain rfl := bad big
    exfalso
    rw [hc] at ran
    simp only [bind_ok,core.result.Result.map_err_err] at ran
    obtain ⟨r,h,ran⟩ := unbind ran
    obtain ⟨e,_,h⟩ := unbind h
    simp only [ok.injEq] at h
    subst h
    simp [residual] at ran
  obtain ⟨count,rfl,count_⟩ := good (by omega)
  have wide : bald_elf_types.Arch.is_32bit layout.arch = ok false := by rw [arch]; simp [bald_elf_types.Arch.is_32bit]
  have big_ : bald_elf_types.Arch.big_endian layout.arch = ok false := by rw [arch]; simp [bald_elf_types.Arch.big_endian]
  rw [hc] at ran
  simp only [bind_ok,core.result.Result.map_err_ok,big_,wide,ite_self,Bool.false_eq_true,ite_false] at ran
  obtain ⟨⟨index',written'⟩,h5,ran⟩ := unbind ran
  obtain ⟨⟨written,index⟩,h7,h6⟩ := unbind h5
  simp only [uncurry_apply_pair,ok.injEq,Prod.mk.injEq] at h6
  obtain ⟨rfl,rfl⟩ := h6
  cases written with
  | Err far =>
    exfalso
    simp only [uncurry_apply_pair,core.result.Result.map_err_err] at ran
    obtain ⟨r,h,ran⟩ := unbind ran
    obtain ⟨e,_,h⟩ := unbind h
    simp only [ok.injEq] at h
    subst h
    simp at ran
  | Ok u =>
  simp only [uncurry_apply_pair,core.result.Result.map_err_ok] at ran
  replace ran := (Aeneas.Std.bind_ok _ _).symm.trans ran
  simp only [ok.injEq,Prod.mk.injEq,true_and] at ran
  refine ⟨old,index,frames,count,frames_,count_,lenO,few,h7,fun same_ => ?_⟩
  rw [← ran,put index (by omega),mid_,stop_,start_]

/-- What layout has settled. The file has room for both sections. -/
structure Room (out : Image) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ)) : Prop where
  sections : ∃ frame head, layout.sections = some { frame, header := some head } ∧
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index layout.outsecs frame = ok osec ∧
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index layout.outsecs head = ok hdr
  stored : osec.sh_type.val ≠ 8 ∧ hdr.sh_type.val ≠ 8
  some_ : osec.size.val ≠ 0
  inside : layout.eh.base.val+layout.eh.size.val ≤ osec.size.val
  file : place osec+osec.size.val ≤ (bytes out).length ∧ place hdr+(12+8*layout.eh.fde_count.val) ≤ (bytes out).length
  high : osec.addr.val+osec.size.val ≤ Std.U64.max
  arch : layout.arch = .X86_64
  narrow : layout.eh.wide_hdr = false
  table : layout.eh.table = .All ∨ layout.eh.table = .Unique
  alone : layout.eh.generated = none

/-- The rows as the table gets them. -/
def Sorted (par : bald_par.Par) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (rows table : alloc.vec.Vec (Std.U64 × Std.U64)) : Prop :=
  ∃ sorted, bald_output_apply_eh.bald_bucket_sort.sort_by_position (σ := σ) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) (BuiltinCopy (Std.U64 × Std.U64))
      write_eh_frame.closure_5.Insts.CoreOpsFunctionFnTupleShared6PairU64U64U64 par rows () = ok sorted ∧
    match layout.eh.table with
    | .Unique => keep_first sorted = ok table
    | _ => sorted = table

theorem no_plan {out : Image} {eh : bald_layout_script_types.EhFrames (σ := σ)} (alone : eh.generated = none) (o : bald_layout_merge_types.OutputSection (σ := σ))
    (all : Slice (bald_layout_merge_types.OutputSection (σ := σ))) (rows : alloc.vec.Vec (Std.U64 × Std.U64)) :
    bald_plt_unwind.write out eh o all rows = ok (.Ok (),out,rows) := by
  unfold bald_plt_unwind.write bald_plt_unwind.write_loop
  simp only [alone,core.option.Option.as_deref,bind_ok]
  rw [LoopRounds.last (y := ((.Ok (),out,rows) : core.result.Result Unit anyhow.Error × Image × alloc.vec.Vec (Std.U64 × Std.U64))) (by rfl)]
  exact Aeneas.Std.bind_ok _ _

/-- `Room` for a link that can have records for the PLT. -/
structure Space (out : Image) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ)) : Prop where
  sections : ∃ frame head, layout.sections = some { frame, header := some head } ∧
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index layout.outsecs frame = ok osec ∧
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index layout.outsecs head = ok hdr
  stored : osec.sh_type.val ≠ 8 ∧ hdr.sh_type.val ≠ 8
  some_ : osec.size.val ≠ 0
  inside : layout.eh.base.val+layout.eh.size.val ≤ osec.size.val
  file : place osec+osec.size.val ≤ (bytes out).length ∧ place hdr+(12+8*layout.eh.fde_count.val) ≤ (bytes out).length
  high : osec.addr.val+osec.size.val ≤ Std.U64.max
  arch : layout.arch = .X86_64
  narrow : layout.eh.wide_hdr = false
  table : layout.eh.table = .All ∨ layout.eh.table = .Unique

omit [Calls σ] in
theorem Room.space {out : Image} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)}
    (room : Room out layout osec hdr) : Space out layout osec hdr :=
  ⟨room.sections,room.stored,room.some_,room.inside,room.file,room.high,room.arch,room.narrow,room.table⟩

/-- **What `write_eh_frame` does around the records for the PLT**, which `bald_plt_unwind.write` adds: the records of the inputs go before them, and the search table is for both. -/
theorem around {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : Image} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} (room : Space out layout osec hdr)
    (alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false)
    (keeps : ∀ {a b : Image} {r s}, bald_plt_unwind.write a layout.eh osec layout.outsecs r = ok (.Ok (),b,s) → (bytes b).length = (bytes a).length)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) :
    ∃ (old body : Slice Std.U8) (first mid : Image) (rows all table : alloc.vec.Vec (Std.U64 × Std.U64)) (slots : alloc.vec.Vec (alloc.vec.Vec bald_input_cache_types.FdeOutputSlot))
      (old' index : Slice Std.U8) (frames : Std.U64) (count : Std.U32),
      old.val.length = layout.eh.size.val ∧ (∀ k < layout.eh.size.val, old.val[k]? = (bytes out)[place osec+layout.eh.base.val+k]?) ∧
      bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } true preserve old = ok (.Ok (rows,slots),body) ∧
      bytes first = (bytes out).setSlice! (place osec+layout.eh.base.val) body.val ∧
      bald_plt_unwind.write first layout.eh osec layout.outsecs rows = ok (.Ok (),mid,all) ∧
      Sorted par layout all table ∧ frames.val = osec.addr.val+layout.eh.base.val ∧ count.val = table.val.length ∧
      old'.val.length = 12+8*table.val.length ∧ table.val.length ≤ layout.eh.fde_count.val ∧
      bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old' hdr.addr frames table.deref count = ok (.Ok (),index) ∧ (index.val.length = old'.val.length →
        bytes image = ((bytes mid).setSlice! (place hdr+(12+8*table.val.length))
          (List.replicate (8*(layout.eh.fde_count.val-table.val.length)) 0#u8)).setSlice! (place hdr) index.val) := by
  obtain ⟨frame,head,secs,at_,hdr_⟩ := room.sections
  obtain ⟨cr,read,quiet⟩ := alone
  have small := out.bytes.ptr.property
  have inside := room.inside
  have file := room.file
  have high := room.high
  unfold write_eh_frame at ran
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
  simp only [same,secs,at_,bind_ok,nob osec room.stored.1,Bool.false_eq_true,ite_false,there,enough,both,
    bald_address_domains.FileOffset.Insts.CoreOpsArithAddU64FileOffset.add,Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,conv,conv',
    core.result.Result.map_err_ok,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or_else,go,go',got,read,quiet,lend,uncurry_apply_pair,
    core.option.Option.is_some] at ran
  obtain ⟨⟨w,body⟩,h1,ran⟩ := unbind ran
  cases w with
  | Err e => simp [residual] at ran
  | Ok w =>
  obtain ⟨rows,slots⟩ := w
  simp only [bind_ok,uncurry_apply_pair] at ran
  obtain ⟨⟨w,mid,all⟩,h0,ran⟩ := unbind ran
  cases w with
  | Err e => simp [residual] at ran
  | Ok w =>
  simp only [bind_ok,uncurry_apply_pair,hdr_,nob hdr room.stored.2,Bool.false_eq_true,ite_false] at ran
  obtain ⟨sorted,h2,ran⟩ := unbind ran
  obtain ⟨unique,h3,ran⟩ := unbind ran
  obtain ⟨table,h4,ran⟩ := unbind ran
  have order : Sorted par layout all table := by
    refine ⟨sorted,h2,?_⟩
    rcases room.table with e | e <;> rw [e] at h3 ⊢ <;>
      simp only [bald_eh_frame_policy.Table.Insts.CoreCmpPartialEqTable.eq,ok.injEq] at h3 <;> subst h3 <;>
      simpa [Aeneas.Std.Discriminant.read_discriminant,bald_eh_frame_policy.Table.read_discriminant] using h4
  have want : write_index par mid layout osec hdr table.deref = ok (.Ok (),image) := by
    rcases room.table with e | e <;> rw [e] at ran <;> simpa only [bind_ok,Bool.false_eq_true,ite_false] using ran
  have len : (bytes mid).length = (bytes out).length := by rw [keeps h0,put]; simp
  have deref_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
  obtain ⟨old',index,frames',count,frames_',count_,len_,few,run,whole⟩ := index_written room.narrow room.arch (by omega) (by rw [len]; exact file.2) want
  rw [deref_] at count_ len_ few whole
  refine ⟨old,body,back body,mid,rows,all,table,slots,old',index,frames',count,?_,fun k lt => ?_,h1,by rw [put,start_],h0,order,frames_',count_,len_,few,run,fun e => ?_⟩
  · rw [slice,List.slice_length]; omega
  · rw [slice,List.slice,List.getElem?_take_of_lt (by omega),List.getElem?_drop,start_]
  · exact whole e

/-- **`write_eh_frame` puts the records where `.eh_frame` has room for them, and their search table into `.eh_frame_hdr`.** Nothing else changes. -/
theorem placed {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : Image} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} (room : Room out layout osec hdr)
    (alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) :
    ∃ (old body : Slice Std.U8) (rows table : alloc.vec.Vec (Std.U64 × Std.U64)) (slots : alloc.vec.Vec (alloc.vec.Vec bald_input_cache_types.FdeOutputSlot))
      (old' index : Slice Std.U8) (frames : Std.U64) (count : Std.U32),
      old.val.length = layout.eh.size.val ∧ (∀ k < layout.eh.size.val, old.val[k]? = (bytes out)[place osec+layout.eh.base.val+k]?) ∧
      bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } true preserve old = ok (.Ok (rows,slots),body) ∧
      Sorted par layout rows table ∧ frames.val = osec.addr.val+layout.eh.base.val ∧ count.val = table.val.length ∧
      old'.val.length = 12+8*table.val.length ∧ table.val.length ≤ layout.eh.fde_count.val ∧
      bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old' hdr.addr frames table.deref count = ok (.Ok (),index) ∧ (index.val.length = old'.val.length →
        bytes image = (((bytes out).setSlice! (place osec+layout.eh.base.val) body.val).setSlice! (place hdr+(12+8*table.val.length))
          (List.replicate (8*(layout.eh.fde_count.val-table.val.length)) 0#u8)).setSlice! (place hdr) index.val) := by
  have keeps : ∀ {a b : Image} {r s}, bald_plt_unwind.write a layout.eh osec layout.outsecs r = ok (.Ok (),b,s) → (bytes b).length = (bytes a).length := by
    intro a b r s h
    rw [no_plan room.alone] at h
    simp only [ok.injEq,Prod.mk.injEq,true_and] at h
    rw [h.1]
  obtain ⟨old,body,first,mid,rows,all,table,slots,old',index,frames,count,a,b,c,start,h,rest⟩ := around room.space alone keeps ran
  rw [no_plan room.alone] at h
  simp only [ok.injEq,Prod.mk.injEq,true_and] at h
  obtain ⟨rfl,rfl⟩ := h
  rw [start] at rest
  exact ⟨old,body,rows,table,slots,old',index,frames,count,a,b,c,rest⟩

theorem stored_at (l x : List Std.U8) (a i : Nat) (fits : a+x.length ≤ l.length) :
    (l.setSlice! a x)[i]? = if a ≤ i ∧ i < a+x.length then x[i-a]? else l[i]? := by
  by_cases c : a ≤ i ∧ i < a+x.length
  · rw [ite_eq_left c]
    exact List.setSlice!_getElem?_middle _ _ _ _ (by omega)
  · rw [ite_eq_right c]
    by_cases i < a
    · exact List.setSlice!_getElem?_prefix _ _ _ _ (by omega)
    · exact List.setSlice!_getElem?_suffix _ _ _ _ (by omega)

/-- What a file holds at each place after `placed`, if the sections do not overlap. -/
theorem holds {l body index : List Std.U8} {a h n tail : Nat} (first : a+body.length ≤ l.length) (second : h+n+tail ≤ l.length)
    (len : index.length = n) (apart : a+body.length ≤ h ∨ h+n+tail ≤ a) :
    let image := ((l.setSlice! a body).setSlice! (h+n) (List.replicate tail 0#u8)).setSlice! h index
    image.length = l.length ∧ (∀ i y, body[i]? = some y → image[a+i]? = some y) ∧ (∀ i y, index[i]? = some y → image[h+i]? = some y) ∧
      (∀ i, i < tail → image[h+n+i]? = some 0#u8) ∧
      ∀ i, (i < a ∨ a+body.length ≤ i) → (i < h ∨ h+n+tail ≤ i) → image[i]? = l[i]? := by
  intro image
  have value (i : Nat) : image[i]? = if h ≤ i ∧ i < h+n then index[i-h]? else if h+n ≤ i ∧ i < h+n+tail then (List.replicate tail 0#u8)[i-(h+n)]?
      else if a ≤ i ∧ i < a+body.length then body[i-a]? else l[i]? := by
    simp only [image]
    rw [stored_at _ _ _ _ (by simp; omega),stored_at _ _ _ _ (by simp; omega),stored_at _ _ _ _ first,len,List.length_replicate]
  refine ⟨by simp [image],fun i y e => ?_,fun i y e => ?_,fun i lt => ?_,fun i o1 o2 => ?_⟩
  · have := (List.getElem?_eq_some_iff.mp e).1
    rw [value,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,e]
  · have := (List.getElem?_eq_some_iff.mp e).1
    rw [value,ite_eq_left (by omega),Nat.add_sub_cancel_left,e]
  · rw [value,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,List.getElem?_replicate,ite_eq_left lt]
  · rw [value,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

#print axioms tail
#print axioms index_written
#print axioms placed
#print axioms around
#print axioms holds
end FrameSections
