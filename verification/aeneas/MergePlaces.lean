import OutputApplyMerge
import PartialLoop

/-! Where an offset in a merged section went, for a table of any length. The
theorems hold for any bucket index, even a wrong one: it only decides where the search starts. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop bald_output_apply_merge
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace MergePlaces
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The offset is in a fragment, and as far into the fragment's copy. The end of the last fragment counts too. -/
def Placed (frags : List bald_layout_merge_types.MergeFrag) (off v : Nat) : Prop :=
  ∃ (i : Nat) (f : bald_layout_merge_types.MergeFrag), frags[i]? = some f ∧ f.in_off.val ≤ off ∧ v = f.out_off.val + (off - f.in_off.val) ∧
    (off < f.in_off.val + f.len.val ∨ i + 1 = frags.length ∧ off = f.in_off.val + f.len.val)

/-- The same for a table of starts, whose last entry is the end of the last fragment. -/
def Started (starts : List bald_merge_starts.FragStart) (off v : Nat) : Prop :=
  (∃ (i : Nat) (f g : bald_merge_starts.FragStart), starts[i]? = some f ∧ starts[i + 1]? = some g ∧ f.in_off.val ≤ off ∧ off < g.in_off.val ∧
    v = f.out_off.val + (off - f.in_off.val)) ∨
  ∃ g, starts.getLast? = some g ∧ off = g.in_off.val ∧ v = g.out_off.val

/-- In both modes of overflow checks, a sum that is returned is the sum modulo the word. -/
theorem sum_checked {a b y : Std.U64} (h : a + b = ok y) : y.val = (a.val + b.val) % 2 ^ 64 := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  obtain ⟨small, is, _⟩ := e
  rw [is, Nat.mod_eq_of_lt (by simpa using small)]

theorem word : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem widened (b : Std.U32) : (core.convert.num.FromU64U32.from b : Std.U64).val = b.val := by
  change (BitVec.setWidth 64 b.bv).toNat = b.bv.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := b.bv.isLt; simp at this ⊢; omega)

theorem sum_wrapped {a b y : Std.U64} (h : lift (core.num.U64.wrapping_add a b) = ok y) : y.val = (a.val + b.val) % 2 ^ 64 := by
  simp only [lift, ok.injEq] at h
  subst h
  rw [core.num.U64.wrapping_add_val_eq]; exact congrArg _ word

theorem next_checked {a y : Std.Usize} (h : a + 1#usize = ok y) (_small : a.val < Std.Usize.max) : y.val = a.val + 1 := by
  have e := UScalar.add_equiv a 1#usize
  rw [h] at e
  simpa using e.2.1

theorem next_wrapped {a y : Std.Usize} (h : lift (core.num.Usize.wrapping_add a 1#usize) = ok y) (small : a.val < Std.Usize.max) : y.val = a.val + 1 := by
  simp only [lift, ok.injEq] at h
  subst h
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  simp only [UScalar.size]; scalar_tac

theorem minus (a : Std.U64) (b : Std.U32) :
    (core.num.U64.wrapping_sub a (core.convert.num.FromU64U32.from b)).val = if b.val ≤ a.val then a.val - b.val else 2 ^ 64 + a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq, widened, word]
  have ha : a.val < 2 ^ 64 := by have := a.hBounds; simpa using this
  have hb : b.val < 2 ^ 32 := by have := b.hBounds; simpa using this
  split <;> omega

variable {T : Type}

/-- Both iterators are at the same entry. -/
def Even (a b : Slice T) (z : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.slice.iter.Iter T)) : Prop :=
  z.fst.slice = a ∧ z.snd.slice = b ∧ z.fst.i = z.snd.i

theorem step {a b : Slice T} {z z' : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.slice.iter.Iter T)} {o : Option (T × T)}
    (even : Even a b z) (ran : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter T)
      (core.iter.traits.iterator.IteratorSliceIter T) z = ok (o, z')) :
    ∀ p, o = some p → a.val[z.fst.i]? = some p.1 ∧ b.val[z.fst.i]? = some p.2 ∧ Even a b z' := by
  rintro ⟨x, y⟩ rfl
  obtain ⟨h1, h2, h3⟩ := even
  simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, core.slice.iter.IteratorSliceIter.next] at ran
  split at ran
  · rename_i in1
    split at ran
    · rename_i in2
      simp at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      subst h1 h2
      refine ⟨?_, ?_, rfl, rfl, by simp [h3]⟩
      · exact List.getElem?_eq_getElem _
      · exact (congrArg (z.snd.slice.val[·]?) h3).trans (List.getElem?_eq_getElem _)
    · simp at ran
  · simp at ran

theorem table_placed {frags : Slice bald_layout_merge_types.MergeFrag} {bucket : bald_merge_radix.PreparedOffsetMap} {off v : Std.U64}
    (ran : bald_layout_merge_types.PreparedFragments.map_offset (.Table frags bucket) off = ok (.Ok v)) : Placed frags.val off.val v.val := by
  unfold bald_layout_merge_types.PreparedFragments.map_offset at ran
  obtain ⟨_, _, ran⟩ := bound ran
  obtain ⟨_, _, ran⟩ := bound ran
  obtain ⟨o, _, ran⟩ := bound ran
  cases o with
  | none => obtain ⟨_, _, ran⟩ := bound ran; simp at ran
  | some start =>
  dsimp only at ran
  obtain ⟨o, last, ran⟩ := bound ran
  simp only [core.slice.Slice.split_last, ok.injEq] at last
  subst last
  cases end_ : frags.val.getLast? with
  | none => simp only [end_, Option.map_none] at ran; obtain ⟨_, _, ran⟩ := bound ran; simp at ran
  | some last =>
  simp only [end_, Option.map_some] at ran
  obtain ⟨o, prior, ran⟩ := bound ran
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get] at prior
  split at prior
  case isFalse => simp only [ok.injEq] at prior; subst prior; obtain ⟨_, _, ran⟩ := bound ran; simp at ran
  rename_i inside
  simp only [ok.injEq] at prior
  subst prior
  dsimp only at ran
  obtain ⟨a, isA, ran⟩ := bound ran
  obtain ⟨n, isN, ran⟩ := bound ran
  obtain ⟨b, isB, ran⟩ := bound ran
  obtain ⟨z, isZ, ran⟩ := bound ran
  have long : 0 < frags.val.length := by
    rcases h : frags.val with _ | _ <;> simp_all
  have small : start.val < frags.val.length := by
    have : start.val ≤ frags.val.length - 1 := by simpa [Slice.length] using inside
    omega
  have n1 : n.val = start.val + 1 := by
    have : start.val < Std.Usize.max := by have := frags.property; omega
    first | exact next_checked isN this | exact next_wrapped isN this
  simp only [core.slice.Slice.iter, ok.injEq] at isA
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at isB
  split at isB
  case isFalse => simp at isB
  simp only [ok.injEq] at isB
  subst isA isB
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok, bind_tc_ok, ok.injEq] at isZ
  subst isZ
  unfold bald_layout_merge_types.PreparedFragments.map_offset_loop at ran
  refine returns (Even _ _) (fun r => ∀ v : Std.U64, r = .Ok v → Placed frags.val off.val v.val) ?_ ⟨rfl, rfl, rfl⟩ ran v rfl
  intro z r even run
  unfold bald_layout_merge_types.PreparedFragments.map_offset_loop.body at run
  obtain ⟨⟨o, z'⟩, next, run⟩ := bound run
  have facts := step even next
  cases o with
  | none =>
    simp only [uncurry, lift, bind_ok, bind_tc_ok] at run
    split at run
    · rename_i le
      have out : ∃ y : Std.U64, y.val = ((core.convert.num.FromU64U32.from last.out_off).val + (core.num.U64.wrapping_sub off (core.convert.num.FromU64U32.from last.in_off)).val) % 2 ^ 64 ∧ r = done (.Ok y) := by
        first
        | (obtain ⟨y, sum, run⟩ := bound run; exact ⟨y, sum_checked sum, by simp only [ok.injEq] at run; exact run.symm⟩)
        | exact ⟨_, sum_wrapped rfl, by simp only [ok.injEq] at run; exact run.symm⟩
      obtain ⟨y, sum, rfl⟩ := out
      rintro _ ⟨⟩
      simp only [UScalar.le_equiv, minus, widened] at le sum
      have h1 := last.in_off.hBounds
      have h2 := last.len.hBounds
      have h3 := last.out_off.hBounds
      simp only [UScalarTy.U32_numBits_eq] at h1 h2 h3
      split at le
      case isFalse => omega
      rename_i after
      rw [ite_eq_left_of_eq_true _ _ (eq_true after)] at sum
      refine ⟨frags.val.length - 1, last, by rw [← List.getLast?_eq_getElem?]; exact end_, after, by omega, ?_⟩
      omega
    · obtain ⟨_, _, run⟩ := bound run
      simp only [ok.injEq] at run
      subst run
      rintro w ⟨⟩
  | some p =>
    obtain ⟨f, g⟩ := p
    obtain ⟨at_, _, even'⟩ := facts _ rfl
    simp only [uncurry, lift, bind_ok, bind_tc_ok] at run
    split at run
    · split at run
      · rename_i lt
        have out : ∃ y : Std.U64, y.val = ((core.convert.num.FromU64U32.from f.out_off).val + (core.num.U64.wrapping_sub off (core.convert.num.FromU64U32.from f.in_off)).val) % 2 ^ 64 ∧ r = done (.Ok y) := by
          first
          | (obtain ⟨y, sum, run⟩ := bound run; exact ⟨y, sum_checked sum, by simp only [ok.injEq] at run; exact run.symm⟩)
          | exact ⟨_, sum_wrapped rfl, by simp only [ok.injEq] at run; exact run.symm⟩
        obtain ⟨y, sum, rfl⟩ := out
        rintro _ ⟨⟩
        simp only [UScalar.lt_equiv, minus, widened] at lt sum
        have h1 := f.in_off.hBounds
        have h2 := f.len.hBounds
        have h3 := f.out_off.hBounds
        simp only [UScalarTy.U32_numBits_eq] at h1 h2 h3
        split at lt
        case isFalse => omega
        rename_i after
        simp only [Slice.drop, Slice.from_val, List.getElem?_drop] at at_
        have at_ : frags.val[start.val + z.fst.i]? = some f := by
          rw [List.getElem?_dropLast] at at_
          split at at_ <;> simp_all
        rw [ite_eq_left_of_eq_true _ _ (eq_true after)] at sum
        exact ⟨_, f, at_, after, by omega, .inl (by omega)⟩
      · obtain ⟨_, _, run⟩ := bound run
        simp only [ok.injEq] at run
        subst run
        rintro w ⟨⟩
    · simp only [ok.injEq] at run
      subst run
      exact even'

theorem starts_placed {t : bald_merge_starts.FragStarts} {off v : Std.U64}
    (ran : bald_merge_starts.FragStarts.map_offset t off = ok (some v)) : Started t.starts.val off.val v.val := by
  unfold bald_merge_starts.FragStarts.map_offset at ran
  obtain ⟨_, _, ran⟩ := bound ran
  obtain ⟨_, _, ran⟩ := bound ran
  obtain ⟨o, _, ran⟩ := bound ran
  cases o with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual] at ran
  | some first =>
  simp only [core.option.Try.branch, bind_ok, bind_tc_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get] at ran
  split at ran
  case isFalse => simp [core.option.FromResidual.from_residual] at ran
  simp only [core.option.Try.branch, bind_ok, bind_tc_ok, core.slice.Slice.iter] at ran
  split at ran
  case isFalse => simp [core.option.FromResidual.from_residual] at ran
  simp only [core.option.Try.branch, bind_ok, bind_tc_ok, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at ran
  unfold bald_merge_starts.FragStarts.map_offset_loop at ran
  refine returns (Even _ _) (fun r => ∀ v : Std.U64, r = some v → Started t.starts.val off.val v.val) ?_ ⟨rfl, rfl, rfl⟩ ran v rfl
  intro z r even run
  unfold bald_merge_starts.FragStarts.map_offset_loop.body at run
  obtain ⟨⟨o, z'⟩, next, run⟩ := bound run
  have facts := step even next
  cases o with
  | none =>
    simp only [uncurry, core.slice.Slice.last, bind_ok, bind_tc_ok] at run
    cases last : (t.starts.drop first).val.getLast? with
    | none =>
      simp only [last, core.option.Option.filter, core.option.Option.map, bind_ok, bind_tc_ok, ok.injEq] at run
      subst run
      rintro w ⟨⟩
    | some g =>
      simp only [last, core.option.Option.filter, core.option.Option.map, lift, bind_ok, bind_tc_ok,
        bald_merge_starts.FragStarts.map_offset.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1FragStartBool.call_once,
        bald_merge_starts.FragStarts.map_offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FragStartU64.call_once] at run
      by_cases same : core.convert.num.FromU64U32.from g.in_off = off
      · simp only [same, decide_true, ite_true, bind_ok, bind_tc_ok, ok.injEq] at run
        subst run
        rintro w ⟨⟩
        refine .inr ⟨g, ?_, by rw [← same, widened], widened _⟩
        simp only [Slice.drop, Slice.from_val, List.getLast?_drop] at last
        split at last <;> simp_all
      · simp only [same, decide_false, Bool.false_eq_true, ite_false, bind_ok, bind_tc_ok, ok.injEq] at run
        subst run
        rintro w ⟨⟩
  | some p =>
    obtain ⟨f, g⟩ := p
    obtain ⟨at_, after_, even'⟩ := facts _ rfl
    simp only [uncurry, lift, bind_ok, bind_tc_ok] at run
    split at run
    · rename_i lt
      have e := U64.checked_sub_bv_spec off (core.convert.num.FromU64U32.from f.in_off)
      cases diff : U64.checked_sub off (core.convert.num.FromU64U32.from f.in_off) with
      | none =>
        simp only [diff, core.option.Try.branch, core.option.FromResidual.from_residual, bind_ok, bind_tc_ok, ok.injEq] at run
        subst run
        rintro w ⟨⟩
      | some d =>
        rw [diff] at e
        simp only [widened] at e
        simp only [diff, core.option.Try.branch, bind_ok, bind_tc_ok] at run
        have out : ∃ y : Std.U64, y.val = ((core.convert.num.FromU64U32.from f.out_off).val + (d).val) % 2 ^ 64 ∧ r = done (some y) := by
          first
          | (obtain ⟨y, sum, run⟩ := bound run; exact ⟨y, sum_checked sum, by simp only [ok.injEq] at run; exact run.symm⟩)
          | exact ⟨_, sum_wrapped rfl, by simp only [ok.injEq] at run; exact run.symm⟩
        obtain ⟨y, sum, rfl⟩ := out
        rintro _ ⟨⟩
        simp only [UScalar.lt_equiv, widened] at lt sum
        have h1 := off.hBounds
        have h3 := f.out_off.hBounds
        have h2 := g.in_off.hBounds
        simp only [UScalarTy.U32_numBits_eq] at h2 h3
        simp only [Slice.drop, Slice.from_val, List.getElem?_drop] at at_ after_
        exact .inl ⟨_, f, g, at_, by rw [← after_]; congr 1; simp; omega, by omega, by omega, by omega⟩
    · simp only [ok.injEq] at run
      subst run
      exact even'

/-- Where a prepared lookup says that the offset went. -/
def Goes : bald_layout_merge_types.PreparedFragments → Nat → Nat → Prop
  | .Table frags _ => Placed frags.val
  | .Starts t => Started t.starts.val

theorem offset_placed {p : bald_layout_merge_types.PreparedFragments} {off v : Std.U64}
    (ran : bald_layout_merge_types.PreparedFragments.map_offset p off = ok (.Ok v)) : Goes p off.val v.val := by
  cases p with
  | Table frags bucket => exact table_placed ran
  | Starts t =>
    unfold bald_layout_merge_types.PreparedFragments.map_offset at ran
    obtain ⟨o, at_, ran⟩ := bound ran
    cases o with
    | none => simp only [core.option.Option.ok_or_else] at ran; obtain ⟨_, _, ran⟩ := bound ran; simp at ran
    | some w =>
      simp only [core.option.Option.ok_or_else, ok.injEq, core.result.Result.Ok.injEq] at ran
      subst ran
      exact starts_placed at_

#print axioms offset_placed

end MergePlaces
