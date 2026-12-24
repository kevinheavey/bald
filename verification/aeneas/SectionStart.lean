import OutputDynMeta
import PartialLoop

/-! Where a dynamic table goes. The function checks what the layout says about its section. -/
open Aeneas Aeneas.Std Result bald_output_dyn_meta
open PartialLoop (Gives)
namespace SectionStart

/-- An error is no place. -/
local macro "fails" : tactic => `(tactic| (
  intro r back m eq
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

private theorem size_ (x : Std.U64) : Gives (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x) fun r => ∀ y, r = .Ok y → y.val = x.val := by
  intro r run y eq
  obtain ⟨r',run',is,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x)
  obtain rfl : r = r' := by rw [run] at run'; simpa using run'
  subst eq
  by_cases small : x.val ≤ Std.Usize.max
  · obtain ⟨z,eq,z_⟩ := is small
    cases eq; exact z_
  · cases no (by omega)

/-- The place that `section_start` returns is the start of the section in the file. The table fits the section and the file. -/
theorem placed (file : Std.Usize) (sections : Slice bald_layout_merge_types.OutputSection) (id : bald_layout_merge_types.OutputSectionId)
    (required : Std.Usize) (label : Str) : Gives (section_start file sections id required label) fun r => ∀ start, r = .Ok start →
      ∃ (i : Std.Usize) (s : bald_layout_merge_types.OutputSection), bald_layout_merge_types.OutputSectionId.index id = ok i ∧ sections.val[i.val]? = some s ∧
        required.val ≤ s.size.val ∧ start.val = UScalar.val (ty := .U64) s.offset ∧ start.val+required.val ≤ file.val := by
  unfold section_start
  refine Gives.step fun i index => Gives.step fun found got => ?_
  have found_ : found = sections.val[i.val]? := by simpa [core.slice.Slice.get] using got.symm
  cases found with
  | none =>
    simp only [core.option.Option.Insts.AnyhowContextTNever.with_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    fails
  | some s =>
    simp only [core.option.Option.Insts.AnyhowContextTNever.with_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine Gives.step fun size sized => ?_
    have sized := size_ _ _ sized
    cases size with
    | Err e =>
      simp only [core.result.Result.map_err]
      refine Gives.step fun r mapped => ?_
      obtain ⟨_,_,mapped⟩ := PartialLoop.bound mapped
      obtain rfl : core.result.Result.Err _ = r := by simpa using mapped
      simp only [bind_ok]
      fails
    | Ok size =>
      simp only [core.result.Result.map_err,bind_ok]
      split
      · repeat refine Gives.step fun _ _ => ?_
        exact Gives.ret fun _ eq => by cases eq
      rename_i enough
      refine Gives.step fun place at_ => ?_
      have at_ := size_ _ _ at_
      cases place with
      | Err e =>
        simp only
        refine Gives.step fun r mapped => ?_
        obtain ⟨_,_,mapped⟩ := PartialLoop.bound mapped
        obtain rfl : core.result.Result.Err _ = r := by simpa using mapped
        simp only [bind_ok]
        fails
      | Ok place =>
        simp only [bind_ok,lift]
        have sum := Std.Usize.checked_add_bv_spec place required
        cases added : Std.Usize.checked_add place required with
        | none =>
          simp only [bind_ok]
          fails
        | some last =>
          rw [added] at sum
          simp only [bind_ok]
          split
          · repeat refine Gives.step fun _ _ => ?_
            exact Gives.ret fun _ eq => by cases eq
          rename_i inside
          refine Gives.ret fun start eq => ?_
          cases eq
          have enough : ¬ required.val > size.val := by simpa using enough
          have inside : ¬ last.val > file.val := by simpa using inside
          have := sized size rfl
          have := sum.2.1
          exact ⟨i,s,index,found_.symm,by omega,at_ place rfl,by omega⟩

#print axioms placed
end SectionStart
