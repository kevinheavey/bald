import FramePltWitness
import IteratorStream
import LoopRounds

/-! `prepare` returns for the program of [FramePltWitness](FramePltWitness.lean), so its example speaks of something. Both records of Bald use the header of the input. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_output_apply_eh
open FramePltWitness
open FrameAdded (Plan Frames)
namespace FramePreparedRuns
-- The two overflow modes need different steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Entries := _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries

/-- `describe` finishes the plan of a section. -/
theorem describes {off : Std.U64} {code : Std.U32} {span header : Std.U64} (small : off.val ≤ 1000) (e : Entries) (plain : e.bias = false) :
    ∃ q : Plan, _root_.bald_output_apply_eh.bald_plt_unwind.x86.describe (σ := Model) (FrameAdded.blank off code span header false true) (some 0#u64) e = ok (.Ok (),q) ∧ q.offset = off := by
  obtain ⟨a,len,start,mask,_,_,run,_⟩ := PltRecord.described (FramePlt.shipped (FrameAdded.blank off code span header false true)) (some 0#u64) ⟨e.split,e.header,e.ibt,e.bias⟩ rfl plain
    (by simp [FramePlt.shipped,FrameAdded.blank,_root_.bald_plt_unwind.bald_plt_unwind_types.Plan.bytes,Array.repeat])
    (by show off.val+28 < 2^32; omega) (by intro c h; cases h; exact Nat.zero_le _)
  refine ⟨.mk none off code span 0#u64 a len false true false 0#u64 start (UScalar.cast .U8 header) mask none,?_,rfl⟩
  show describe_ _ _ _ = _
  unfold describe_
  rw [run,bind_ok]
  exact bind_ok (.mk none off code span 0#u64 a len false true false 0#u64 start (UScalar.cast .U8 header) mask none : Plan) _

/-- The relocation of the input lies behind the header. -/
theorem quiet : ∃ j, core.iter.traits.iterator.Iterator.any.default _root_.bald_output_apply_eh.bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela
    _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool (.Full ⟨rows,0⟩) (⟨(),0#u32,24#u32,0#u64,.Cie 0#u32⟩ : FrameAdded.Frag (σ := Model)) = ok (false,j) := by
  have listed : rows.val = [⟨32#u64,0x100000002#u64,0#i64⟩] := by simp [rows]
  have reads : IteratorStream.Reads _root_.bald_output_apply_eh.bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
      (.Full ⟨rows,0⟩ : _root_.bald_output_apply_eh.bald_reloc_records.iter.Iter (σ := Model)) [⟨32#u64,0x100000002#u64,0#i64⟩] := by
    refine .cons (j := .Full ⟨rows,1⟩) ?_ (.nil (j := .Full ⟨rows,1⟩) ?_)
    · show (core.slice.iter.IteratorSliceIter.next ⟨rows,0⟩ >>= _) = _
      rw [(LoopRounds.item rows 0 _ [] listed).1]; exact Aeneas.Std.bind_ok _ _
    · show (core.slice.iter.IteratorSliceIter.next ⟨rows,1⟩ >>= _) = _
      rw [LoopRounds.noItem rows 1 (by rw [listed]; rfl)]; exact Aeneas.Std.bind_ok _ _
  obtain ⟨j,run⟩ := IteratorStream.findOn (_root_.bald_output_apply_eh.bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela (σ := Model)) _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool
    (⟨(),0#u32,24#u32,0#u64,.Cie 0#u32⟩ : FrameAdded.Frag (σ := Model)) (xs := [⟨32#u64,0x100000002#u64,0#i64⟩]) (fun _ => false) reads fun y m => by
      have is : y = ⟨32#u64,0x100000002#u64,0#i64⟩ := List.mem_singleton.mp m
      subst is
      show _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool.call_mut _ _ = _
      unfold _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool.call_mut
      have both := And.intro (show (core.convert.num.FromU64U32.from 0#u32 + core.convert.num.FromU64U32.from 24#u32 : Result Std.U64) = ok 24#u64 by rfl)
        (show Std.U64.wrapping_add (core.convert.num.FromU64U32.from 0#u32) (core.convert.num.FromU64U32.from 24#u32) = 24#u64 by rfl)
      simp only [lift,bind_ok]
      simp only [both,bind_ok]
      have out : core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 { start := core.convert.num.FromU64U32.from 0#u32, «end» := 24#u64 } 32#u64 = ok false := by
        unfold core.ops.range.Range.contains
        simp [core.cmp.PartialOrdU64,core.cmp.impls.PartialOrdU64.le,core.cmp.impls.PartialOrdU64.lt,liftFun2]
      rw [out]; exact bind_ok _ _
  refine ⟨j,?_⟩
  unfold core.iter.traits.iterator.Iterator.any.default
  rw [run]; exact Aeneas.Std.bind_ok _ _


abbrev head : FrameAdded.Frag (σ := Model) := ⟨(),0#u32,24#u32,0#u64,.Cie 0#u32⟩

/-- The header of the input has the bytes of `standard`. -/
theorem usual {a : Std.Array Std.U8 24#usize} (is : a.val = PltRecord.header false) : ∃ x : Slice Std.U8,
    _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared4SliceU8.call_once (σ := Model) (FrameWitness.data,head) () = ok (some x) ∧
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) (some x) (some a.to_slice) = ok true := by
  have both := And.intro (show ((UScalar.cast .Usize 0#u32 : Std.Usize) + (UScalar.cast .Usize 24#u32 : Std.Usize) : Result Std.Usize) = ok 24#usize by
      obtain ⟨z,add,_,is⟩ := Straight.plusSize (UScalar.cast .Usize 0#u32) (UScalar.cast .Usize 24#u32) (by simp; scalar_tac)
      rw [add]; exact congrArg ok (UScalar.eq_of_val_eq (is.trans (by simp))))
    (show (core.num.Usize.wrapping_add (UScalar.cast .Usize 0#u32) (UScalar.cast .Usize 24#u32) : Std.Usize) = 24#usize by
      obtain ⟨z,_,wrap,is⟩ := Straight.plusSize (UScalar.cast .Usize 0#u32) (UScalar.cast .Usize 24#u32) (by simp; scalar_tac)
      exact wrap.trans (UScalar.eq_of_val_eq (is.trans (by simp))))
  have data : FrameWitness.data.val.length = 48 := by simp [FrameWitness.data]
  obtain ⟨x,cut,is_⟩ : ∃ x, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) FrameWitness.data { start := UScalar.cast .Usize 0#u32, «end» := 24#usize } = ok (some x) ∧
      x.val = FrameWitness.data.val.take 24 := by
    show ∃ x, core.slice.index.SliceIndexRangeUsizeSlice.get _ _ = _ ∧ _
    unfold core.slice.index.SliceIndexRangeUsizeSlice.get
    split
    · refine ⟨_,rfl,?_⟩
      simp [List.slice]
    · rename_i no
      exact absurd ⟨by simp,by simp [data]⟩ no
  refine ⟨x,?_,?_⟩
  · unfold _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared4SliceU8.call_once
    simp only [lift,bind_ok]
    first
      | (show ((UScalar.cast .Usize 0#u32 : Std.Usize) + (UScalar.cast .Usize 24#u32 : Std.Usize) >>= fun i =>
          core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) FrameWitness.data { start := UScalar.cast .Usize 0#u32, «end» := i }) = _
         rw [both.1]; exact (bind_ok _ _).trans cut)
      | (show core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) FrameWitness.data
          { start := UScalar.cast .Usize 0#u32, «end» := core.num.Usize.wrapping_add (UScalar.cast .Usize 0#u32) (UScalar.cast .Usize 24#u32) } = _
         rw [both.2]; exact cut)
  show core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x a.to_slice = _
  rw [core.slice.cmp.PartialEqSlice.eq_u8,is_,Array.val_to_slice,is]
  exact congrArg ok (by decide +kernel)

open _root_.bald_output_apply_eh.bald_plt_unwind in
/-- One round of the loop finishes the plan. -/
theorem round {i i1 a i4 v b t o1 i5 b1 b2 o2 i6 b3} {size : Std.U64} {n : Std.Usize} {off : Std.U64} {code : Std.U32} {span : Std.U64} (small : off.val ≤ 1000) (few : n.val ≤ 10)
    {st : Std.Array Std.U8 24#usize} (is : st.val = PltRecord.header false) :
    ∃ (q : Plan) (size' : Std.U64) (n' : Std.Usize), attach_one_loop (σ := Model) ⟨alloc.vec.Vec.deref inputs.frags,0⟩ i i1 a size n i4 v b t none o1 i5 b1 b2 o2 i6 b3 files false
      (FrameAdded.blank off code span i6 false true) st = ok (size',n',q,none) ∧ size'.val = off.val+q.len.val+4 ∧ n'.val = n.val+1 := by
  obtain ⟨q,made,at_⟩ := describes (code := code) (span := span) (header := i6) small ⟨o2.isSome,i6 != 0#u64,b3,false⟩ rfl
  obtain ⟨x,cut,same⟩ := usual is
  obtain ⟨j,none_⟩ := quiet
  have there : (alloc.vec.Vec.deref inputs.frags : Slice (FrameAdded.Frag (σ := Model))).val.drop 0 = head :: [⟨(),24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] := by
    unfold alloc.vec.Vec.deref; rw [Slice.from_val]; simp [inputs]
  have byte : (core.convert.num.FromU64U8.from q.len).val = q.len.val := by simp
  have low : q.len.val < 256 := q.len.bv.isLt
  obtain ⟨m,sum,first⟩ : ∃ m, U64.checked_add q.offset (core.convert.num.FromU64U8.from q.len) = some m ∧ m.val = off.val+q.len.val := by
    have h := U64.checked_add_bv_spec q.offset (core.convert.num.FromU64U8.from q.len)
    cases eq : U64.checked_add q.offset (core.convert.num.FromU64U8.from q.len) with
    | none => rw [eq,at_] at h; scalar_tac
    | some v => rw [eq] at h; exact ⟨v,rfl,by rw [h.2.1,at_,byte]⟩
  obtain ⟨m',sum',second⟩ : ∃ m', U64.checked_add m 4#u64 = some m' ∧ m'.val = m.val+4 := by
    have h := U64.checked_add_bv_spec m 4#u64
    cases eq : U64.checked_add m 4#u64 with
    | none => rw [eq] at h; scalar_tac
    | some v => rw [eq] at h; exact ⟨v,rfl,h.2.1⟩
  obtain ⟨n',next,third⟩ : ∃ n', Usize.checked_add n 1#usize = some n' ∧ n'.val = n.val+1 := by
    have h := Usize.checked_add_bv_spec n 1#usize
    cases eq : Usize.checked_add n 1#usize with
    | none => rw [eq] at h; scalar_tac
    | some v => rw [eq] at h; exact ⟨v,rfl,h.2.1⟩
  obtain ⟨d,less,fourth⟩ : ∃ d, U64.checked_sub off 0#u64 = some d ∧ d.val = off.val := by
    have h := U64.checked_sub_bv_spec off 0#u64
    cases eq : U64.checked_sub off 0#u64 with
    | none => rw [eq] at h; scalar_tac
    | some v => rw [eq] at h; exact ⟨v,rfl,by scalar_tac⟩
  have near : core.option.Option.is_none_or attach_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool (some d) () = ok false := by
    show attach_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once () d = _
    have both := And.intro (show (core.convert.num.FromU64U32.from core.num.U32.MAX - 4#u64 : Result Std.U64) = ok 4294967291#u64 by rfl)
      (show Std.U64.wrapping_sub (core.convert.num.FromU64U32.from core.num.U32.MAX) 4#u64 = 4294967291#u64 by rfl)
    unfold attach_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
    simp only [lift,bind_ok]
    simp only [both,bind_ok]
    have : ¬d > 4294967291#u64 := fun big => by
      have : (4294967291#u64 : Std.U64).val < d.val := big
      have : (4294967291#u64 : Std.U64).val = 4294967291 := rfl
      omega
    simp [this]
  have whole : _root_.bald_output_apply_eh.bald_layout_script_types.EhFrames.rewrite_record (σ := Model) ⟨i,i1,a,size,n,i4,v,b,t,none,o1,i5,b1,b2⟩ 0#u64 = ok none := by
    simp [_root_.bald_output_apply_eh.bald_layout_script_types.EhFrames.rewrite_record,core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual]
  have only_ : files.index_usize 0#usize = ok (by blank_ : FrameAdded.File (σ := Model)) := by
    unfold Slice.index_usize files
    simp
  refine ⟨q,m',n',?_,by omega,third⟩
  unfold attach_one_loop
  refine LoopRounds.last ?_
  unfold attach_one_loop.body
  rw [(LoopRounds.item _ 0 _ _ there).1]
  refine (Straight.pass rfl _).trans ?_
  dsimp only
  refine (Straight.pass (x := (.Cie 0#u32,⟨alloc.vec.Vec.deref inputs.frags,0+1⟩,true)) (Straight.pass (r := ok true) rfl _) _).trans ?_
  have less : U64.checked_sub (_root_.bald_output_apply_eh.bald_plt_unwind_types.Plan.offset (FrameAdded.blank off code span i6 false true)) 0#u64 = some d := less
  have b1_ : _root_.bald_output_apply_eh.bald_input_types.InputSectionId.file (σ := Model) () = ok () := rfl
  have b2_ : _root_.bald_output_apply_eh.bald_input_types.FileId.index (σ := Model) () = ok 0#usize := rfl
  have b3_ : _root_.bald_output_apply_eh.bald_input_types.InputSectionId.section (σ := Model) () = ok () := rfl
  have b4_ : _root_.bald_output_apply_eh.bald_input_types.SectionId.index (σ := Model) () = ok 0#usize := rfl
  have b5_ : ∀ f k, _root_.bald_output_apply_eh.bald_input_types.ObjectFile.section_bytes (σ := Model) f k = ok (.Ok FrameWitness.data) := fun _ _ => rfl
  have b6_ : ∀ f k, _root_.bald_output_apply_eh.bald_input_types.ObjectFile.relas_for (σ := Model) f k = ok (.Ok (.Full rows)) := fun _ _ => rfl
  have b7_ : _root_.bald_output_apply_eh.bald_reloc_records.Relocations.iter (σ := Model) (.Full rows) = ok (.Full ⟨rows,0⟩) := rfl
  have record : core.option.Option.map_or_else attach_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared4SliceU8 attach_one.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4RecordOptionShared5SliceU8 none
      (FrameWitness.data,head) () = ok (some x) := cut
  simp only [bind_ok,uncurry_apply_pair,ite_true,lift,less,near,Bool.false_eq_true,ite_false,b1_,b2_,b3_,b4_,b5_,b6_,b7_,only_,whole,record,same,none_,made,
    core.result.Result.Insts.CoreOpsTry.branch,sum,sum',next,core.option.Option.and_then,core.option.Option.ok_or_else,attach_one.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
  refine (Straight.pass made _).trans ?_
  simp only [bind_ok,uncurry_apply_pair,sum,sum']

/-- What stays the same from one call to the next. -/
structure Ready (eh : Frames (σ := Model)) : Prop where
  frags : eh.frags = inputs.frags
  proof : eh.header_proof = none
  input : eh.input = .Gnu
  size : 52 ≤ eh.size.val ∧ eh.size.val ≤ 600

/-- **`attach_one` returns.** The first record of the input is the usual header, so the loop ends there. -/
theorem attached {eh : Frames (σ := Model)} (ready : Ready eh) (small : eh.size.val ≤ 320) (fewer : eh.fde_count.val ≤ 10) {plt : bald_layout_types.PltSections} (plain : plt.retpoline = false)
    {sections : Slice Section_} {s : Section_} (index : SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections plt.code = ok s) (some_ : s.size ≠ 0#u64) :
    ∃ eh', _root_.bald_output_apply_eh.bald_plt_unwind.attach_one eh plt sections (.X86_64,files,⟨false,false⟩) = ok (.Ok (),eh') ∧ Ready eh' ∧ eh'.size.val ≤ eh.size.val+255 ∧ eh'.fde_count.val = eh.fde_count.val+1 := by
  obtain ⟨frags,proof,input,⟨low,_⟩⟩ := ready
  have there : (inputs.frags : alloc.vec.Vec (FrameAdded.Frag (σ := Model))).val.drop 0 = ⟨(),0#u32,24#u32,0#u64,.Cie 0#u32⟩ :: [⟨(),24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] := by simp [inputs]
  have family : bald_elf_types.Arch.is_x86_family .X86_64 = ok true := by simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
  have wide : bald_elf_types.Arch.is_x86_64 .X86_64 = ok true := by simp [bald_elf_types.Arch.is_x86_64]
  have some_input : bald_eh_frame_policy.Input.Insts.CoreCmpPartialEqInput.eq eh.input .None = ok false := by
    rw [input]; simp [bald_eh_frame_policy.Input.Insts.CoreCmpPartialEqInput.eq,Discriminant.read_discriminant,bald_eh_frame_policy.Input.read_discriminant]
  unfold _root_.bald_output_apply_eh.bald_plt_unwind.attach_one
  simp only [uncurry_apply_pair,some_input,bind_ok,plain,Bool.false_eq_true,ite_false,family,ite_true,index,some_,wide,lift]
  have plan : _root_.bald_output_apply_eh.bald_plt_unwind.empty_plan eh plt.code s.size =
      ok (.mk none (core.num.U64.saturating_sub eh.size 4#u64) plt.code s.size 0#u64 (Array.repeat 128#usize 0#u8) 0#u8 false false false (core.num.U64.saturating_sub eh.size 4#u64) 0#u8 0#u8 0#u8 none) := by unfold _root_.bald_output_apply_eh.bald_plt_unwind.empty_plan; exact bind_ok _ _
  obtain ⟨st,std,is⟩ := PltRecord.standard_exact false
  have std : _root_.bald_output_apply_eh.bald_plt_unwind.x86.standard (σ := Model) true false = ok st := std
  have offset : (core.num.U64.saturating_sub eh.size 4#u64).val = eh.size.val-4 := by
    change (BitVec.ofNat 64 (max 0 (eh.size.val-4))).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨q,size',n',ran,grown,more⟩ := round (i := eh.input_type) (i1 := eh.input_align_power) (a := eh.frags) (i4 := eh.base) (v := eh.unsorted) (b := eh.wide_hdr) (t := eh.table) (o1 := eh.generated)
    (i5 := eh.input) (b1 := eh.count_estimated) (b2 := eh.header_implied) (o2 := plt.lazy) (i6 := plt.header_size) (b3 := plt.ibt) (size := eh.size) (n := eh.fde_count)
    (off := core.num.U64.saturating_sub eh.size 4#u64) (code := plt.code) (span := s.size) (by omega) (by omega) is
  have below : q.len.val < 256 := q.len.bv.isLt
  refine ⟨{ eh with size := size', fde_count := n', generated := some (FrameAdded.before q eh.generated) },?_,⟨frags,proof,input,⟨by show 52 ≤ size'.val; omega,by show size'.val ≤ 600; omega⟩⟩,by show size'.val ≤ _; omega,more⟩
  rw [plan,bind_ok,std,bind_ok,proof]
  refine (Straight.pass (x := inputs.frags) (by rw [frags]; rfl) _).trans ?_
  refine (Straight.pass (x := (⟨alloc.vec.Vec.deref inputs.frags,0⟩ : core.slice.iter.Iter (FrameAdded.Frag (σ := Model)))) rfl _).trans ?_
  refine (Straight.pass ran _).trans ?_
  rfl

/-- The program's two sections with entries. -/
theorem returns_ : ∃ last, _root_.bald_output_apply_eh.bald_plt_unwind.prepare inputs (some dynamic) files (layout none).outsecs (.X86_64,⟨false,false⟩) false = ok (.Ok (),last) := by
  have start : Ready inputs := ⟨rfl,rfl,rfl,by decide⟩
  have one : (layout none).outsecs.val[(0#u32 : Std.U32).val]? = some { empty with addr := 0x401000#u64, size := 64#u64 } := by simp [layout]
  have two : (layout none).outsecs.val[(1#u32 : Std.U32).val]? = some { empty with addr := 0x401040#u64, size := 48#u64 } := by simp [layout]
  obtain ⟨mid,first,ready,size,count⟩ := attached start (by decide) (by decide) (plt := { entries with code := 0#u32, header_size := 16#u64, entry_size := 16#u64 }) rfl (index_ one) (by simp)
  have small : mid.size.val ≤ 320 := by have : inputs.size.val = 52 := rfl; omega
  have few : mid.fde_count.val ≤ 10 := by have : inputs.fde_count.val = 1 := rfl; omega
  obtain ⟨last,second,_⟩ := attached ready small few (plt := entries) rfl (index_ two) (by simp)
  have other : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc32 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  refine ⟨last,?_⟩
  have both : _root_.bald_output_apply_eh.bald_plt_unwind.attach inputs entries (layout none).outsecs (.X86_64,files,⟨false,false⟩) = ok (.Ok (),last) := by
    unfold _root_.bald_output_apply_eh.bald_plt_unwind.attach
    simp only [uncurry_apply_pair,other,bind_ok,Bool.false_eq_true,ite_false,show bald_elf_types.Arch.is_ppc64 .X86_64 = ok false from rfl]
    refine (Straight.pass first _).trans ?_
    simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    exact second
  unfold _root_.bald_output_apply_eh.bald_plt_unwind.prepare
  simp only [uncurry_apply_pair]
  refine (Straight.pass (x := some entries) rfl _).trans ?_
  dsimp only
  refine (Straight.pass both _).trans ?_
  simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Bool.false_eq_true,ite_false]

#print axioms returns_
end FramePreparedRuns
