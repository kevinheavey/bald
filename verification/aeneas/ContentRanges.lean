import OutputContentValidate
import ParLaws
import LoopRounds
import Straight

/-! The checks that `bald-output-content` makes before its workers write through
shared, unchecked ranges: copy jobs are apart from each other, and each lies in the
output section of its span. -/
open Aeneas Aeneas.Std Result bald_output_content_validate bald_output_apply_types
open bald_layout_merge_types (OutputSection)
open ParLaws LoopRounds
namespace ContentRanges
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- The byte after a job. -/
def stop (j : Job) : Nat := j.output.start.val + j.output.len.val

/-- `OutputRange::within`, the only constructor, makes sure of this. -/
def Whole (jobs : Slice Job) : Prop := ∀ j ∈ jobs.val, stop j ≤ Std.Usize.max

omit [Foreign σ] [ForeignCalls σ] in
theorem stop_ok {j : Job} (h : stop j ≤ Std.Usize.max) : ∃ e : Std.Usize, OutputRange.end j.output = ok e ∧ e.val = stop j := by
  obtain ⟨z, run, wrap, is⟩ := Straight.plusSize j.output.start j.output.len (by simpa [stop] using h)
  exact ⟨z, by first | exact run | (unfold OutputRange.end; rw [wrap]), is⟩

omit [Foreign σ] [ForeignCalls σ] in
theorem gives_min {Self Item : Type} {inst : rayon.iter.IndexedParallelIterator Self Item} {i : Self} {xs : List Item}
    (h : Gives inst.ParallelIteratorInst i xs) : Gives (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator inst) ⟨i⟩ xs := h

/-- The jobs go up in the file without an overlap, and end inside it. -/
structure Apart (jobs : List Job) (n : Nat) : Prop where
  pairs : jobs.Pairwise fun a b => stop a ≤ b.output.start.val
  inside : ∀ j ∈ jobs, stop j ≤ n

theorem misplaced (jobs : Slice Job) (n : Std.Usize) (whole : Whole jobs) (i : Std.Usize) (j : Job) (here : jobs.val[i.val]? = some j) :
    ∃ b, validate_jobs.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5JobBool.call (jobs, n) (i, j) = ok b ∧
      (b = false → stop j ≤ n.val ∧ ∀ k, i.val = k + 1 → ∀ p, jobs.val[k]? = some p → stop p ≤ j.output.start.val) := by
  obtain ⟨e, end_j, ve⟩ := stop_ok (whole j (List.mem_of_getElem? here))
  have sub := Usize.checked_sub_bv_spec i 1#usize
  have inside := (List.getElem?_eq_some_iff.mp here).1
  unfold validate_jobs.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5JobBool.call
  cases prev : Usize.checked_sub i 1#usize with
  | none =>
    rw [prev] at sub
    have c : ¬ j.output.start.val < (0#usize : Std.Usize).val := by simp
    · refine ⟨e > n, by simp [lift, prev, core.option.Option.map_or, OutputRange.impl.start, c, end_j], ?_⟩
      intro small
      refine ⟨by simp at small; scalar_tac, fun k hk => ?_⟩
      simp at sub; scalar_tac
  | some m =>
    rw [prev] at sub
    have vm : m.val + 1 = i.val := by simp at sub; scalar_tac
    have at_m : m.val < jobs.val.length := by omega
    obtain ⟨e', end_p, ve'⟩ := stop_ok (whole jobs.val[m.val] (List.getElem_mem at_m))
    have get : Slice.index_usize jobs m = ok jobs.val[m.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem at_m]
    have mapped : core.option.Option.map_or validate_jobs.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
        (some m) 0#usize jobs = ok e' := by
      simp [core.option.Option.map_or, validate_jobs.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once, get, end_p]
    by_cases c : j.output.start.val < e'.val
    · exact ⟨true, by simp [lift, prev, mapped, OutputRange.impl.start, c], by simp⟩
    · refine ⟨e > n, by simp [lift, prev, mapped, OutputRange.impl.start, c, end_j], ?_⟩
      intro small
      refine ⟨by simp at small; scalar_tac, fun k hk p hp => ?_⟩
      obtain rfl : k = m.val := by omega
      rw [List.getElem?_eq_getElem at_m, Option.some.injEq] at hp
      subst hp
      rw [← ve']; omega

theorem size_ok : ∃ w, PARALLEL_JOBS = ok w := by
  unfold PARALLEL_JOBS; exact ⟨_, Straight.shl (t := .Usize) 1#usize 13#i32 (by simp; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])⟩

omit [Foreign σ] [ForeignCalls σ] in
/-- Neighbours that do not overlap make a list without an overlap. -/
theorem apart_of_next (jobs : List Job) (n : Nat) (inside : ∀ j ∈ jobs, stop j ≤ n)
    (next : ∀ k p j, jobs[k]? = some p → jobs[k+1]? = some j → stop p ≤ j.output.start.val) : Apart jobs n := by
  refine ⟨?_, inside⟩
  have far : ∀ d k p j, jobs[k]? = some p → jobs[k+d+1]? = some j → stop p ≤ j.output.start.val := by
    intro d
    induction d with
    | zero => exact fun k p j => next k p j
    | succ d ih =>
      intro k p j hp hj
      have mid : k+d+1 < jobs.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; omega
      have a := ih k p _ hp (List.getElem?_eq_getElem mid)
      have b := next (k+d+1) _ j (List.getElem?_eq_getElem mid) hj
      have : stop jobs[k+d+1] = jobs[k+d+1].output.start.val + jobs[k+d+1].output.len.val := rfl
      omega
  rw [List.pairwise_iff_getElem]
  intro a b ha hb lt
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b-a-1, by omega⟩
  exact far d a _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)

/-- A list that `validate_jobs` accepts. -/
theorem jobs_apart (par : bald_par.Par) (jobs : Slice Job) (sources : Option (Slice bald_input_types.ObjectFile × bald_layout_placement.Deletions))
    (n : Std.Usize) (whole : Whole jobs) (accepted : validate_jobs par jobs sources n = ok (.Ok ())) : Apart jobs.val n.val := by
  obtain ⟨ys, run, items, numbers⟩ := numbered_ok jobs.val 0 (by scalar_tac)
  have g := gives_min (inst := rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
    (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Job)) (gives_enumerate (gives_iter par jobs) run)
  have at_ys : ∀ (k : Nat) (j : Job), jobs.val[k]? = some j → ∃ i : Std.Usize, i.val = k ∧ (i, j) ∈ ys := by
    intro k j hk
    have len : k < jobs.val.length := (List.getElem?_eq_some_iff.mp hk).1
    have len' : k < ys.length := by rw [← items, List.length_map] at len; exact len
    refine ⟨ys[k].1, ?_, ?_⟩
    · have := congrArg (·[k]?) numbers
      simpa [len', len] using this
    · have := congrArg (·[k]?) items
      rw [hk] at this
      have e : ys[k].2 = j := by simpa [len'] using this
      rw [← e]; exact List.getElem_mem len'
  have at_jobs : ∀ x ∈ ys, jobs.val[x.1.val]? = some x.2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have a := congrArg (·[k]?) numbers
    have b := congrArg (·[k]?) items
    have len : k < jobs.val.length := by rw [← items, List.length_map]; exact hk
    have a' : ys[k].1.val = k := by simpa [hk, len] using a
    rw [a', ← b]; simp [hk]
  classical
  let bad := fun x : Std.Usize × Job => if h : jobs.val[x.1.val]? = some x.2 then (misplaced jobs n whole x.1 x.2 h).choose else false
  have call : ∀ x ∈ ys, validate_jobs.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5JobBool.call (jobs, n) x = ok (bad x) := by
    intro x hx
    simp only [bad, at_jobs x hx, _root_.dite_true]
    exact (misplaced jobs n whole x.1 x.2 (at_jobs x hx)).choose_spec.1
  have found := any_ok (fn := validate_jobs.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5JobBool) (jobs, n) g call
  obtain ⟨w, hw⟩ := size_ok
  have fine : ys.any bad = false := by
    cases c : ys.any bad with
    | false => rfl
    | true =>
      rw [c] at found
      unfold validate_jobs at accepted
      simp only [bald_par.Par.iter, rayon.iter.IntoParallelRefIterator.Blanket, SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT,
        rayon.iter.IndexedParallelIterator.enumerate.default, rayon.iter.IndexedParallelIterator.with_min_len.default,
        bald_par.Adapts.adapted, id, hw, bind_ok] at accepted
      erw [found] at accepted
      simp [bald_error.internal] at accepted
  have good : ∀ k j, jobs.val[k]? = some j → stop j ≤ n.val ∧ ∀ k', k = k' + 1 → ∀ p, jobs.val[k']? = some p → stop p ≤ j.output.start.val := by
    intro k j hk
    obtain ⟨i, rfl, mem⟩ := at_ys k j hk
    have no : bad (i, j) = false := by simpa using (List.any_eq_false.mp fine) _ mem
    simp only [bad, hk, _root_.dite_true] at no
    exact (misplaced jobs n whole i j hk).choose_spec.2 no
  refine apart_of_next _ _ (fun j hj => ?_) fun k p j hp hj => (good (k+1) j hj).2 k rfl p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  exact (good k _ (List.getElem?_eq_getElem hk)).1

/-- A job lies in the output section of a span that holds its index. -/
def Placed (spans : List JobSpan) (outsecs : List OutputSection) (n k : Nat) (j : Job) : Prop :=
  ∃ span ∈ spans, ∃ sec, outsecs[span.output_section.val]? = some sec ∧
    span.start.val ≤ k ∧ k < span.start.val + span.len.val ∧
    sec.offset.val ≤ j.output.start.val ∧ stop j ≤ sec.offset.val + sec.size.val ∧ sec.offset.val + sec.size.val ≤ n

omit [Foreign σ] [ForeignCalls σ] in
/-- The indices of a span that is not empty. An overflow gives an empty range. -/
theorem range_ok {span : JobSpan} {r : core.ops.range.Range Std.Usize} (run : JobSpan.range span = ok r) (some : r.start.val < r.end.val) :
    r.start.val = span.start.val ∧ r.end.val = span.start.val + span.len.val := by
  have va : (UScalar.cast .Usize span.start).val = span.start.val := by simp
  have vb : (UScalar.cast .Usize span.len).val = span.len.val := by simp
  unfold JobSpan.range at run
  simp only [lift, bind_ok] at run
  generalize UScalar.cast .Usize span.start = a at run va
  generalize UScalar.cast .Usize span.len = b at run vb
  rw [← va, ← vb]
  by_cases fits : a.val + b.val ≤ Std.Usize.max
  · obtain ⟨z, add, wrap, is⟩ := Straight.plusSize a b fits
    first | rw [add] at run | rw [wrap] at run
    simp only [bind_ok, ok.injEq] at run
    subst run
    exact ⟨rfl, is⟩
  · exfalso
    first
    | have way := UScalar.add_equiv a b
      cases sum : a + b with
      | ret z => rw [sum] at way; simp at way; scalar_tac
      | vis e k => rw [sum] at run; simp at run
      | div => rw [sum] at run; simp at run
    | simp only [ok.injEq] at run
      subst run
      have w := Usize.wrapping_add_val_eq a b
      dsimp only at some
      rw [w] at some
      have size : UScalar.size .Usize = Std.Usize.max + 1 := by
        have := Nat.two_pow_pos System.Platform.numBits
        simp only [UScalar.size, Usize.max_def, UScalarTy.numBits, Usize.numBits]
        omega
      rw [size, Nat.mod_eq_sub_mod (by omega)] at some
      have := Nat.mod_le (a.val + b.val - (Std.Usize.max + 1)) (Std.Usize.max + 1)
      have hb : b.val ≤ Std.Usize.max := by scalar_tac
      omega

theorem outside (lo hi : Std.Usize) (j : Job) (whole : stop j ≤ Std.Usize.max) :
    validate_spans.closure_3.Insts.CoreOpsFunctionFnTupleShared6JobBool.call (lo, hi) j =
      ok (decide (j.output.start.val < lo.val) || decide (hi.val < stop j)) := by
  obtain ⟨e, end_j, ve⟩ := stop_ok whole
  unfold validate_spans.closure_3.Insts.CoreOpsFunctionFnTupleShared6JobBool.call
  by_cases c : j.output.start.val < lo.val
  · simp [OutputRange.impl.start, c]
  · simp [OutputRange.impl.start, c, end_j, ← ve]

omit [Foreign σ] [ForeignCalls σ] in
theorem narrow (x : bald_address_domains.FileOffset) :
    (∃ y : Std.Usize, Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∨
      Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from x = ok (.Err ()) := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x
  unfold Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from
  cases run : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x with
  | ret r =>
    rw [run] at spec
    simp only [WP.spec_ok] at spec
    by_cases fits : x.val ≤ Std.Usize.max
    · obtain ⟨y, rfl, vy⟩ := spec.1 fits
      exact .inl ⟨y, rfl, vy⟩
    · rw [spec.2 (by omega)]; exact .inr rfl
  | vis e k => rw [run] at spec; simp at spec
  | div => rw [run] at spec; simp at spec

/-- The end of a section, if the file offset and the native width hold it. -/
theorem section_end (at_ : bald_address_domains.FileOffset) (size : Std.U64) :
    ∃ o, bald_address_domains.FileOffset.checked_add at_ size = ok o ∧
      ((∃ hi : Std.Usize, core.option.Option.and_then validate_spans.closure_2.Insts.CoreOpsFunctionFnOnceTupleFileOffsetOptionUsize o () = ok (some hi) ∧
        hi.val = at_.val + size.val) ∨
      core.option.Option.and_then validate_spans.closure_2.Insts.CoreOpsFunctionFnOnceTupleFileOffsetOptionUsize o () = ok none) := by
  have spec := U64.checked_add_bv_spec at_ size
  unfold bald_address_domains.FileOffset.checked_add
  cases sum : U64.checked_add at_ size with
  | none => exact ⟨none, by simp [lift, sum], .inr (by simp [core.option.Option.and_then])⟩
  | some z =>
    rw [sum] at spec
    refine ⟨some z, by simp [lift, sum], ?_⟩
    rcases narrow z with ⟨hi, run, v⟩ | run
    · exact .inl ⟨hi, by simp [core.option.Option.and_then, validate_spans.closure_2.Insts.CoreOpsFunctionFnOnceTupleFileOffsetOptionUsize.call_once,
        run, core.result.Result.ok], by rw [v]; exact spec.2.1⟩
    · exact .inr (by simp [core.option.Option.and_then, validate_spans.closure_2.Insts.CoreOpsFunctionFnOnceTupleFileOffsetOptionUsize.call_once,
        run, core.result.Result.ok])

theorem round (par : bald_par.Par) (jobs : Slice Job) (whole : Whole jobs) (spans : Slice JobSpan) (outsecs : Slice OutputSection)
    (n next : Std.Usize) (i : Nat) (seen : alloc.vec.Vec Bool) :
    ∀ step, validate_spans_loop.body par jobs outsecs n ⟨spans, i⟩ next seen = ok step →
      match step with
      | .cont (it, next', _) => it = ⟨spans, i+1⟩ ∧ i < spans.val.length ∧ next.val ≤ next'.val ∧
          ∀ k j, next.val ≤ k → k < next'.val → jobs.val[k]? = some j → Placed spans.val outsecs.val n.val k j
      | .done r => r = .Ok () → next.val = jobs.val.length := by
  intro step run
  unfold validate_spans_loop.body at run
  cases rest : spans.val.drop i with
  | nil =>
    rw [noItem spans i rest] at run
    simp only [bind_ok] at run
    split at run
    · simp [bald_error.internal] at run; subst run; simp
    · rename_i c
      have c : next.val = jobs.val.length := by simpa using c
      simp at run; subst run; exact fun _ => c
  | cons span xs =>
    obtain ⟨here, _, mem⟩ := item spans i span xs rest
    rw [here] at run
    simp only [bind_ok] at run
    simp at run
    cases hr : JobSpan.range span with
    | vis e k => simp [hr] at run
    | div => simp [hr] at run
    | ret r =>
    have empty : core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize r = ok (!decide (r.start.val < r.end.val)) := by
      simp [core.ops.range.Range.is_empty, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt]
    by_cases some : r.start.val < r.end.val
    swap
    · simp [hr, bald_error.internal, empty, some] at run; subst run; simp
    obtain ⟨vs, ve⟩ := range_ok hr some
    by_cases same : r.start.val = next.val
    swap
    · simp [hr, bald_error.internal, empty, some, same] at run; subst run; simp
    have more : ¬ r.end.val ≤ next.val := by omega
    have more' : next.val < r.end.val := by omega
    by_cases inside : jobs.val.length < r.end.val
    · simp [hr, bald_error.internal, empty, some, more, more', same, inside] at run; subst run; simp
    generalize ix : (UScalar.cast .Usize span.output_section : Std.Usize) = at_sec at run
    have vix : at_sec.val = span.output_section.val := by rw [← ix]; simp
    have index : bald_layout_merge_types.OutputSectionId.index span.output_section = ok at_sec := by
      simp [bald_layout_merge_types.OutputSectionId.index, ix]
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice OutputSection) outsecs at_sec = ok outsecs.val[at_sec.val]? := by
      simp [core.slice.Slice.get, core.slice.index.Usize.get]
    simp [hr, bald_error.internal, empty, some, more, more', same, inside, index, get,
      core.option.Option.Insts.Bald_errorInternalErrorExt.with_internal_context, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    cases sec_is : outsecs.val[at_sec.val]? with
    | none => simp [sec_is, more] at run; subst run; simp
    | some sec =>
    cases old : seen.index_mut_usize at_sec with
    | vis e k => simp [sec_is, old, more] at run
    | div => simp [sec_is, old, more] at run
    | ret pair =>
    obtain ⟨b, back⟩ := pair
    cases b with
    | true => simp [sec_is, old, more] at run; subst run; simp
    | false =>
    simp [sec_is, old, more] at run
    rcases narrow sec.offset with ⟨lo, run_lo, v_lo⟩ | run_lo
    swap
    · simp [run_lo, core.result.Result.map_err, validate_spans.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
        bald_error.implementation.integer_context] at run
      subst run; simp
    obtain ⟨o, run_o, ⟨hi, run_hi, v_hi⟩ | run_hi⟩ := section_end sec.offset sec.size
    swap
    · simp [run_lo, core.result.Result.map_err, run_o, run_hi, core.option.Option.Insts.AnyhowContextTNever.context] at run
      subst run; simp
    by_cases big : n.val < hi.val
    · simp [run_lo, core.result.Result.map_err, run_o, run_hi, core.option.Option.Insts.AnyhowContextTNever.context, big] at run
      subst run; simp
    obtain ⟨w, hw⟩ := size_ok
    have cut : ∃ part, core.slice.index.SliceIndexRangeUsizeSlice.index r jobs = ok part ∧ part.val = jobs.val.slice r.start.val r.end.val := by
      refine ⟨_, by unfold core.slice.index.SliceIndexRangeUsizeSlice.index; rw [ite_eq_left ⟨by scalar_tac, by scalar_tac⟩], by simp⟩
    obtain ⟨part, run_part, is_part⟩ := cut
    have sub : ∀ j ∈ part.val, stop j ≤ Std.Usize.max := by
      intro j hj
      rw [is_part, List.slice] at hj
      exact whole j (List.mem_of_mem_drop (List.mem_of_mem_take hj))
    have found := any_ok (fn := validate_spans.closure_3.Insts.CoreOpsFunctionFnTupleShared6JobBool) (lo, hi)
      (gives_min (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Job) (gives_iter par part))
      fun j hj => outside lo hi j (sub j hj)
    simp [run_lo, core.result.Result.map_err, run_o, run_hi, core.option.Option.Insts.AnyhowContextTNever.context, big, run_part, hw,
      bald_par.Par.iter, rayon.iter.IntoParallelRefIterator.Blanket, SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT,
      rayon.iter.IndexedParallelIterator.with_min_len.default] at run
    erw [found] at run
    cases any : part.val.any fun j => decide (j.output.start.val < lo.val) || decide (hi.val < stop j) with
    | true => simp [any] at run; subst run; simp
    | false =>
    simp [any] at run
    subst run
    refine ⟨rfl, ?_, by omega, ?_⟩
    · by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at rest; simp at rest
    intro k j low high at_k
    have mem_j : j ∈ part.val := by
      rw [is_part, List.slice]
      apply List.mem_of_getElem? (i := k - r.start.val)
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show r.start.val + (k - r.start.val) = k by omega]
      exact at_k
    have fine := (List.any_eq_false.mp any) j mem_j
    simp at fine
    exact ⟨span, mem, sec, vix ▸ sec_is, by omega, by omega, by omega, by omega, by omega⟩

theorem rounds (par : bald_par.Par) (jobs : Slice Job) (whole : Whole jobs) (spans : Slice JobSpan) (outsecs : Slice OutputSection)
    (n : Std.Usize) : ∀ (left i : Nat) (next : Std.Usize) (seen : alloc.vec.Vec Bool), spans.val.length - i = left →
      validate_spans_loop ⟨spans, i⟩ par jobs outsecs n next seen = ok (.Ok ()) →
      ∀ k j, next.val ≤ k → jobs.val[k]? = some j → Placed spans.val outsecs.val n.val k j := by
  intro left
  induction left with
  | zero =>
    intro i next seen e run k j low at_k
    unfold validate_spans_loop at run
    rw [loop.eq_1] at run
    dsimp only at run
    cases body : validate_spans_loop.body par jobs outsecs n ⟨spans, i⟩ next seen with
    | vis e k => rw [body] at run; simp at run
    | div => rw [body] at run; simp at run
    | ret step =>
      have fact := round par jobs whole spans outsecs n next i seen step body
      cases step with
      | cont x => obtain ⟨_, lt, _⟩ := fact; omega
      | done r =>
        rw [body] at run; simp at run
        have := (List.getElem?_eq_some_iff.mp at_k).1
        have := fact run; omega
  | succ left ih =>
    intro i next seen e run k j low at_k
    unfold validate_spans_loop at run
    rw [loop.eq_1] at run
    dsimp only at run
    cases body : validate_spans_loop.body par jobs outsecs n ⟨spans, i⟩ next seen with
    | vis e k => rw [body] at run; simp at run
    | div => rw [body] at run; simp at run
    | ret step =>
      have fact := round par jobs whole spans outsecs n next i seen step body
      cases step with
      | done r =>
        rw [body] at run; simp at run
        have := (List.getElem?_eq_some_iff.mp at_k).1
        have := fact run; omega
      | cont x =>
        obtain ⟨it, next', seen'⟩ := x
        obtain ⟨rfl, lt, up, placed⟩ := fact
        rw [body] at run
        by_cases c : k < next'.val
        · exact placed k j low c at_k
        · exact ih (i+1) next' seen' (by omega) (by simpa [validate_spans_loop] using run) k j (by omega) at_k

/-- A list and spans that `validate_spans` accepts: each job lies in the output section of its span. -/
theorem jobs_placed (par : bald_par.Par) (jobs : Slice Job) (whole : Whole jobs) (spans : Slice JobSpan) (outsecs : Slice OutputSection)
    (n : Std.Usize) (accepted : validate_spans par jobs spans outsecs n = ok (.Ok ())) :
    ∀ k j, jobs.val[k]? = some j → Placed spans.val outsecs.val n.val k j := by
  intro k j at_k
  have len := (List.getElem?_eq_some_iff.mp at_k).1
  have full : core.slice.Slice.is_empty jobs = ok false := by
    simp [core.slice.Slice.is_empty]; intro none; simp [none] at len
  unfold validate_spans at accepted
  rw [full] at accepted
  simp only [bind_ok, Bool.false_eq_true, ite_false] at accepted
  cases vec : alloc.vec.from_elem_global core.clone.CloneBool false (Slice.len outsecs) with
  | vis e k => rw [vec] at accepted; simp at accepted
  | div => rw [vec] at accepted; simp at accepted
  | ret seen =>
    rw [vec] at accepted
    exact rounds par jobs whole spans outsecs n _ 0 0#usize seen rfl (by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using accepted) k j (by simp) at_k

/-- No byte of the output has two accepted jobs, so the workers' writes do not meet. -/
theorem one_job {jobs : List Job} {n : Nat} (apart : Apart jobs n) {a b : Nat} {j j' : Job} (at_a : jobs[a]? = some j) (at_b : jobs[b]? = some j')
    {x : Nat} (inside : j.output.start.val ≤ x ∧ x < stop j) (inside' : j'.output.start.val ≤ x ∧ x < stop j') : a = b := by
  have pairs := List.pairwise_iff_getElem.mp apart.pairs
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp at_a
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp at_b
  rcases Nat.lt_trichotomy a b with lt | eq | lt
  · have := pairs a b ha hb lt; omega
  · exact eq
  · have := pairs b a hb ha lt; omega

#print axioms misplaced
#print axioms outside
#print axioms jobs_apart
#print axioms jobs_placed
#print axioms one_job

end ContentRanges
