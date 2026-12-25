import LoopRun
import Straight
import LayoutScriptPhdrMembers

/-! The section that PT_INTERP describes, in a link without a script. -/
open Aeneas Aeneas.Std Result bald_layout_script_phdr_members
set_option linter.unusedSimpArgs false
namespace Interpreter
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The section with the name `.interp`, by the table of names. -/
abbrev by_name (names : interpreter_section.closure) : Result (Option bald_layout_merge_types.OutputSectionId) :=
  interpreter_section.closure.Insts.CoreOpsFunctionFnOnceTupleOptionOutputSectionId.call_once names ()

/-- **The program names its loader in a loaded section with bytes.** It is the section that Bald made for the loader's name. If there is none, it is the one
that the inputs call `.interp`. If the section isn't loaded or is empty, there is no PT_INTERP. -/
theorem loaded (sections : Slice bald_layout_merge_types.OutputSection) (names : interpreter_section.closure) (plans : Slice bald_layout_script_types.ScriptSecPlan)
    (plain : plans.val = []) (generated found : Option bald_layout_merge_types.OutputSectionId)
    (own : generated.isSome → found = generated) (else_ : generated = none → by_name names = ok found)
    (there : ∀ id, found = some id → id.val < sections.val.length) :
    interpreter_section sections names plans generated =
      ok (found.filter fun id => (sections.val[id.val]?).any fun s => s.flags.val.testBit 1 && decide (0 < s.size.val)) := by
  have pick : core.option.Option.or_else (interpreter_section.closure.Insts.CoreOpsFunctionFnOnceTupleOptionOutputSectionId) generated names = ok found := by
    cases generated with
    | some id => rw [own rfl]; rfl
    | none => exact else_ rfl
  unfold interpreter_section
  refine (Straight.pass pick _).trans ?_
  cases found with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some id =>
    obtain ⟨s,at_⟩ : ∃ s, sections.val[id.val]? = some s := ⟨_,List.getElem?_eq_getElem (there id rfl)⟩
    have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by simp only [bald_elf_types.SHF_ALLOC]; rfl
    have flag : ((s.flags &&& 2#u64) != 0#u64) = s.flags.val.testBit 1 := by
      have e : (s.flags &&& 2#u64).val = (s.flags.val.testBit 1).toNat * 2^1 := by
        rw [UScalar.val_and]; exact Nat.and_two_pow _ 1
      have z : ((s.flags &&& 2#u64) = 0#u64) ↔ (s.flags &&& 2#u64).val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
      rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,z,e]
      cases s.flags.val.testBit 1 <;> simp
    have get : bald_layout_merge_types.OutputSectionId.index id = ok (UScalar.cast .Usize id) := by simp [bald_layout_merge_types.OutputSectionId.index]
    have here : Slice.index_usize sections (UScalar.cast .Usize id) = ok s := LoopRun.peek (by simpa using at_)
    simp only [core.option.Try.branch,bind_ok]
    refine (Straight.pass get _).trans ((Straight.pass here _).trans ((Straight.pass alloc _).trans ?_))
    simp only [lift,bind_ok,flag]
    rw [Option.filter_some,at_,Option.any_some]
    cases s.flags.val.testBit 1 with
    | false => simp [core.bool.Bool.then_some]
    | true =>
      by_cases more : 0 < s.size.val
      · have more' : s.size > 0#u64 := more
        simp [more,more',core.bool.Bool.then_some]
      · -- An empty section, and no plans.
        have less : ¬ s.size > 0#u64 := more
        have open_ := core.iter.traits.iterator.Iterator.Yields.ofSlice plans 0
        rw [plain] at open_
        obtain ⟨j,run,-⟩ := open_.any (interpreter_section.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3ScriptSecPlanBool (σ := σ)) id
          (fun _ => false) (by simp)
        have run : core.slice.iter.IteratorSliceIter.any (interpreter_section.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3ScriptSecPlanBool (σ := σ))
            ⟨plans,0⟩ id = ok (false,j) := run
        simp only [ite_true,ite_eq_right less,core.slice.Slice.iter,bind_ok,decide_eq_false more]
        rw [show (core.slice.iter.IteratorSliceIter.any _ _ _) = _ from run]
        simp [core.bool.Bool.then_some]

#print axioms loaded
end Interpreter
