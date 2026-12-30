import PeWriteImage
import YieldLoop
import PeLinkEdited
import LinkBytes
import ParLaws

/-! Where Bald puts trap instructions before anything else is written: only in the raw data of code sections. So every other byte is still as the file began, which is zero. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_image
open PartialLoop (Gives)
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
namespace TrapFill
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Prepared := bald_pe_write_prepare.Prepared (σ := σ)

/-- These bytes of the file are the raw data of a code section, up to the next multiple of the file alignment. -/
def Code (p : Prepared (σ := σ)) (e : Nat × Nat) : Prop :=
  ∃ id ∈ p.order.val, ∃ s w, p.outsecs.val[UScalar.val (ty := .U32) id]? = some s ∧ s.has_raw = true ∧ s.chars &&& bald_coff_types.IMAGE_SCN_CNT_CODE ≠ 0#u32 ∧
    p.arm64ec = false ∧ (do let n ← bald_pe_write_plan.OutSec.raw_size s; bald_pe_write_plan.aligned_size n p.file_align) = ok (.Ok w) ∧ e = (s.file_off.val,w.val)

private theorem at_place (l : List Std.U8) (i : Nat) : (bytes l).data[i]? = l[i]?.map LinkBytes.raw := by
  unfold bytes
  simp

/-- Writing into a range of the file changes nothing else. -/
theorem range_edited {s t u : Slice Std.U8} {r : core.ops.range.Range Std.Usize} {back}
    (cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r = ok (t,back)) (len : u.val.length = t.val.length) :
    Edited (bytes s.val) (bytes (back u).val) [(r.start.val,r.end.val-r.start.val)] := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at cut
  have bounds : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length := by
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
    split at cut
    · rename_i h; exact ⟨by simpa using h.1,by simpa using h.2⟩
    · simp at cut
  obtain ⟨⟨t',back'⟩,run,_,tl,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r s bounds.1 bounds.2)
  have same := cut.symm.trans run
  simp only [Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  rw [put]
  have tl : t.val.length = r.end.val-r.start.val := tl
  refine ⟨by simp [LinkBytes.bytes_size],fun i free => ?_⟩
  have free := free _ (.head _)
  dsimp only at free
  rw [at_place,at_place,Slice.setSlice!_val]
  rcases free with lt | ge
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ lt]
  · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by have : (Slice.val u).length = u.val.length := rfl; omega)]

theorem range_of {len : Std.Usize} {off : Std.U64} {w : Std.Usize} {field : Str} {r} (run : bald_pe_write_plan.output_range len off w field = ok (.Ok r)) :
    r.start.val = off.val ∧ r.end.val = off.val+w.val := by
  unfold bald_pe_write_plan.output_range at run
  obtain ⟨x,one,_,none_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec off)
  rename_i some_
  by_cases small : off.val ≤ Std.Usize.max
  · obtain ⟨start,rfl,sv⟩ := some_ small
    simp only [one,bind_ok,bind_tc_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,
      core.option.Option.Insts.AnyhowContextTNever.with_context] at run
    cases sum : Usize.checked_add start w with
    | none =>
      simp only [sum,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_ok,bind_tc_ok] at run
      simp at run
    | some stop =>
      have ev : stop.val = start.val+w.val := by
        have := Usize.checked_add_bv_spec start w
        rw [sum] at this
        exact this.2.1
      simp only [sum,bind_ok,bind_tc_ok] at run
      split at run
      · repeat obtain ⟨_,_,run⟩ := PartialLoop.bound run
        simp at run
      · obtain rfl : (⟨start,stop⟩ : core.ops.range.Range Std.Usize) = r := by simpa using run
        exact ⟨sv,by dsimp only; omega⟩
  · obtain rfl := none_ (by omega)
    simp only [one,bind_ok,bind_tc_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨m,hm,run⟩ := PartialLoop.bound run
    obtain ⟨_,_,hm⟩ := PartialLoop.bound hm
    simp only [Result.ok.injEq] at hm
    subst hm
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

theorem filled_length {par : bald_par.Par} {n : Std.Usize} {t : Slice Std.U8} {c back c'} (cut : par.chunks_mut t n = ok (c,back))
    (run : rayon.iter.ParallelIterator.for_each.default (rayon.slice.chunks.ChunksMut.Insts.RayonIterParallelIteratorMutDataSlice Std.U8)
      fill_code_padding.closure_1.Insts.CoreOpsFunctionFnTupleMut4SliceU8Tuple c () = ok c') : (back c').val.length = t.val.length := by
  unfold bald_par.Par.chunks_mut at cut
  split at cut
  · simp at cut
  simp only [Result.ok.injEq,Prod.mk.injEq] at cut
  obtain ⟨rfl,rfl⟩ := cut
  simp only [rayon.iter.ParallelIterator.for_each.default,rayon.iter.ParallelIterator.ForEach.run] at run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  exact ParLaws.chunks_mut_put run

/-- Taking a slice apart into chunks keeps its length. -/
theorem chunks_length {t : Slice Std.U8} {c} {back : Slice (Std.Array Std.U8 4#usize) × Slice Std.U8 → Slice Std.U8} (cut : core.slice.Slice.as_chunks_mut 4#usize t = ok (c,back)) (d) : (back d).val.length = t.val.length := by
  unfold core.slice.Slice.as_chunks_mut at cut
  obtain ⟨_,_,cut⟩ := PartialLoop.bound cut
  simp only [Result.ok.injEq,Prod.mk.injEq] at cut
  obtain ⟨_,rfl⟩ := cut
  dsimp only
  split
  · rename_i h
    have four (l : List (Std.Array Std.U8 4#usize)) : (l.flatMap (·.val)).length = 4*l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; have := x.property; simp at this ⊢; omega
    rw [Slice.from_val,List.length_append,four]
    have := h.1
    have := h.2
    simp at *
    omega
  · rfl

private theorem index_is {id : bald_pe_write_types.OutputSectionId} {k : Std.Usize} (run : bald_pe_write_types.OutputSectionId.index id = ok k) : k.val = UScalar.val (ty := .U32) id := by
  unfold bald_pe_write_types.OutputSectionId.index at run
  have run : UScalar.cast .Usize id = k := by simpa using run
  rw [← run,UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le id.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))

/-- **Until the first writer, only code sections have anything but zeros:** the function that puts in the traps changes nothing else. -/
theorem trapped {par : bald_par.Par} {file file' : Slice Std.U8} {p : Prepared (σ := σ)} {r} (run : fill_code_padding par file p = ok (r,file')) :
    ∃ edits, Edited (bytes file.val) (bytes file'.val) edits ∧ ∀ e ∈ edits, Code p e := by
  unfold fill_code_padding at run
  obtain ⟨it,hi,run⟩ := PartialLoop.bound run
  have hi : it = ⟨p.order.deref,0⟩ := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter] using hi.symm
  subst hi
  unfold fill_code_padding_loop0 at run
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofSlice p.order.deref 0) (fun i f => (i,f)) (fun _ f => ∃ edits, Edited (bytes file.val) (bytes f.val) edits ∧ ∀ e ∈ edits, Code p e)
    (post := fun r => ∃ edits, Edited (bytes file.val) (bytes r.2.val) edits ∧ ∀ e ∈ edits, Code p e) ?_ ?_ ⟨[],.refl,by simp⟩ _ run
  · intro i j id f before next own inv
    dsimp only
    unfold fill_code_padding_loop0.body
    have next : core.slice.iter.IteratorSliceIter.next i = ok (some id,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun k hk => Gives.step fun s hs => ?_
    have hs := PartialLoop.got s hs
    rw [index_is hk] at hs
    split
    case isFalse => exact Gives.ret ⟨f,rfl,inv⟩
    rename_i raw
    simp only [lift,bind_ok,bind_tc_ok]
    split
    · exact Gives.ret ⟨f,rfl,inv⟩
    rename_i code
    split
    · exact Gives.ret ⟨f,rfl,inv⟩
    rename_i ec
    refine Gives.step fun n hn => Gives.step fun a ha => ?_
    cases a with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      exact Gives.step fun _ _ => Gives.ret inv
    | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    obtain ⟨x,one,some_,none_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec w)
    simp only [one,bind_ok,bind_tc_ok]
    by_cases small : w.val ≤ Std.Usize.max
    case neg =>
      obtain rfl := none_ (by omega)
      simp only [core.result.Result.map_err]
      refine Gives.step fun m hm => ?_
      obtain ⟨_,_,hm⟩ := PartialLoop.bound hm
      simp only [Result.ok.injEq] at hm
      subst hm
      simp only [bind_ok,bind_tc_ok]
      exact Gives.step fun _ _ => Gives.ret inv
    obtain ⟨v,rfl,vv⟩ := some_ small
    simp only [core.result.Result.map_err,bind_ok,bind_tc_ok]
    refine Gives.step fun rng hr => ?_
    cases rng with
    | Err e =>
      simp only [bind_ok,bind_tc_ok]
      exact Gives.step fun _ _ => Gives.ret inv
    | Ok rng =>
    simp only [bind_ok,bind_tc_ok]
    obtain ⟨sv,ev⟩ := range_of hr
    -- Whatever goes into the range, it is that of a code section.
    have more : ∀ {t u : Slice Std.U8} {back}, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) f rng = ok (t,back) →
        u.val.length = t.val.length → ∃ edits, Edited (bytes file.val) (bytes (back u).val) edits ∧ ∀ e ∈ edits, Code p e := by
      intro t u back cut len
      obtain ⟨edits,edited,all⟩ := inv
      refine ⟨_,edited.trans (range_edited cut len),fun e mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact all e mem
      · refine ⟨id,by simpa [alloc.vec.Vec.deref] using own,s,w,hs,raw,code,by simpa using ec,by rw [hn]; exact (bind_ok n _).trans ha,?_⟩
        rw [List.mem_singleton.mp mem,sv,ev,vv,Nat.add_sub_cancel_left]
    split
    · refine Gives.step fun ⟨t,back⟩ cut => ?_
      refine Gives.step fun ⟨⟨c,rest⟩,back2⟩ cut2 => ?_
      refine Gives.step fun ⟨it,back3⟩ _ => ?_
      refine Gives.step fun ⟨im,back4⟩ _ => ?_
      exact Gives.ret ⟨_,rfl,more cut (chunks_length cut2 _)⟩
    · refine Gives.step fun ⟨t,back⟩ cut => ?_
      refine Gives.step fun piece _ => ?_
      refine Gives.step fun ⟨c,back2⟩ cut2 => ?_
      refine Gives.step fun c' each => ?_
      exact Gives.ret ⟨_,rfl,more cut (filled_length cut2 each)⟩
  · intro i j f next inv
    dsimp only
    unfold fill_code_padding_loop0.body
    have next : core.slice.iter.IteratorSliceIter.next i = ok (none,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    exact Gives.ret inv

#print axioms trapped
end TrapFill
