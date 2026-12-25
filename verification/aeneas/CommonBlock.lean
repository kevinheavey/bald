import CommonPack

/-! The COMMON symbols of a link go behind everything else in their output section. -/
open Aeneas Aeneas.Std Result
namespace CommonBlock
open bald_layout_common_storage
open CommonPack (Row item)
open RunPacking (Fits)
open AlignUp (Power)
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false

private theorem first {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- **`append_block`** packs the symbols from the end of the section on, in the order of the list, and records their offsets behind the
others. The section then ends with the block, and its alignment is a multiple of that of each symbol. -/
theorem block_exact {commons : Slice Row} {old new : bald_layout_merge_types.OutputSection}
    {offsets out : alloc.vec.Vec (bald_input_types.GlobalId × Std.U64)} (room : offsets.val.length + commons.val.length ≤ Std.Usize.max)
    (run : append_block commons old offsets = ok (.Ok (),new,out)) :
    ∃ added, out.val = offsets.val ++ added ∧ added.map Prod.fst = commons.val.map Prod.fst ∧
      (added.map (·.2.val),new.size.val) = RunPacking.pack old.size.val (commons.val.map item) ∧
      new = {old with size := new.size, align := new.align} ∧ old.align.val ≤ new.align.val ∧ ∀ x ∈ commons.val, x.2.2.val ≤ new.align.val := by
  obtain ⟨r,out',added,packed,appended,done_⟩ := CommonPack.pack_exact commons old.size offsets room
  unfold append_block pack at run
  rw [packed] at run
  by_cases good : (∀ x ∈ commons.val, Power x.2.2) ∧ Fits old.size.val (commons.val.map item)
  swap
  · rw [done_.fails good] at run
    simp [core.option.Option.ok_or_else,overflow,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,P.Insts.CoreOpsFunctionFnOnceTupleError,
      P.Insts.CoreOpsFunctionFnOnceTupleError.call_once] at run
    obtain ⟨_,_,run⟩ := first run
    obtain ⟨_,_,run⟩ := first run
    obtain ⟨_,_,run⟩ := first run
    simp at run
  obtain ⟨stop,top,rfl,places,ids,most⟩ := done_.fits good.1 good.2
  have behind := appended (by simp)
  simp [core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,lift] at run
  obtain ⟨rfl,rfl⟩ := run
  have big : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl Nat.max n ∧ ∀ x ∈ l, x ≤ l.foldl Nat.max n := by
    intro l
    induction l with
    | nil => exact fun n => ⟨Nat.le_refl _,by simp⟩
    | cons y l ih =>
      intro n
      obtain ⟨a,b⟩ := ih (Nat.max n y)
      refine ⟨(Nat.le_max_left _ _).trans a,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact (Nat.le_max_right _ _).trans a
      · exact b x m
  have both : old.align.val ≤ (core.cmp.impls.OrdU64.max old.align top).val ∧ top.val ≤ (core.cmp.impls.OrdU64.max old.align top).val := by
    simp only [core.cmp.impls.OrdU64.max]; split <;> constructor <;> scalar_tac
  exact ⟨added,behind,ids,places,rfl,both.1,fun x m => (by rw [most]; exact (big _ _).2 _ (List.mem_map_of_mem m) : x.2.2.val ≤ top.val).trans both.2⟩

#print axioms block_exact
end CommonBlock
