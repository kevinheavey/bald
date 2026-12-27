import DriverEarlyClassify
import ElfFinishResolution
import Straight

/-! The real prepass root. Its two foreign calls are downstream of the
guard. Even when reached, neither can manufacture an Ok(None) return. -/
open Aeneas Aeneas.Std Result bald_elf_finish_resolution
open bald_layout_bin_classify bald_input_types bald_performance_policy
open core.iter.traits.iterator
namespace LinkReference.Equivalence.DriverEarlyClassify

set_option maxHeartbeats 1000000

theorem production (n : Std.Usize) :
    ∃ p, merge.PRODUCTION = ok p ∧
      p.parallel_bin n = ok (decide (8192 ≤ n.val)) := by
  have policy : ∃ p, merge.PRODUCTION = ok p ∧ p.parallel_bin_min_sections = 8192#usize := by
    rw [merge.PRODUCTION]
    have shift (x : Std.Usize) := Straight.shl x 20#i32 (by
      constructor
      · decide
      · change 20 < System.Platform.numBits
        have := System.Platform.numBits_eq
        omega)
    straight [shift]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨p,e,h⟩ := policy
  refine ⟨p,e,?_⟩
  rw [merge.MergePolicy.parallel_bin,h]
  simp

variable {σ : Type} [Foreign σ]

def headers (obj : ObjectFile (σ := σ)) : Input :=
  ⟨obj.sections.val.map fun h => h.sh_flags.val⟩

theorem population (files : Slice (ObjectFile (σ := σ))) :
    count (files.val.map headers) =
      ((files.val.map fun o => Slice.len o.sections).map UScalar.val).sum := by
  simp [count,headers,Function.comp_def]

theorem totals (files : Slice (ObjectFile (σ := σ)))
    (fits : count (files.val.map headers) ≤ Std.Usize.max) :
    let sum := Iterator.sum.default (IteratorMap (IteratorSliceIter ObjectFile)
      classify_all.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared6ObjectFileUsize)
    ∃ n, sum core.iter.traits.accum.checked.SumUsize ⟨⟨files,0⟩,()⟩ = ok n ∧
      sum core.iter.traits.accum.wrapping.SumUsize ⟨⟨files,0⟩,()⟩ = ok n ∧
      n.val = count (files.val.map headers) := by
  rw [population] at fits ⊢
  have src : (IteratorSliceIter ObjectFile).Yields ⟨files,0⟩ files.val := by
    simpa only [List.drop_zero] using Iterator.Yields.ofSlice files 0
  exact (src.map classify_all.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared6ObjectFileUsize
    () (fun o => Slice.len o.sections) (fun _ _ => rfl)).sumUsize fits

private theorem next {α β : Type} {m : Result α} {k : α → Result β} {r : β}
    (run : (m >>= k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  revert run
  cases m <;> simp

variable [Calls σ] (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))
  (files : Slice (ObjectFile (σ := σ))) (discarded : Slice (Option (alloc.vec.Vec Bool)))
  (debug : bald_layout_bin_names.DebugOutput)
  (scripts : Option (bald_script_sections.Sections (σ := σ)) × Option (bald_script_sections.Sections (σ := σ)))
  (naming : bald_layout_bin_names.OrphanNaming (σ := σ))

-- The selected Sum implementation differs between translations.
set_option linter.unusedSimpArgs false in
theorem classify_exact (forced : Bool) (fits : count (files.val.map headers) ≤ Std.Usize.max) :
    classify_all par storage files discarded debug scripts naming forced = ok (.Ok none) ↔
      forced = false ∧ count (files.val.map headers) < 8192 := by
  obtain ⟨n,a,b,value⟩ := totals files fits
  obtain ⟨p,policy,test⟩ := production n
  cases scripts
  simp only [classify_all,core.slice.Slice.iter,Iterator.map.default,bind_ok,a,b,policy,test,value]
  cases forced <;> by_cases h : 8192 ≤ count (files.val.map headers) <;>
    simp only [h,decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      ← Nat.not_le,iff_false,iff_true,eq_self,not_true_eq_false,not_false_eq_true,and_true,and_false,true_and,false_and]
  all_goals try rfl
  all_goals
    intro run
    obtain ⟨_,_,rest⟩ := next run
    obtain ⟨_,_,rest⟩ := next rest
    obtain ⟨_,_,rest⟩ := next rest
    obtain ⟨r,_,rest⟩ := next rest
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at rest

/-- Equality of the two skip observations. The unobserved parallel result
can be a class, an error, or a failure to return. -/
theorem implements_skip (icf : Bool) (fits : count (files.val.map headers) ≤ Std.Usize.max) :
    classify_all par storage files discarded debug scripts naming (force icf (files.val.map headers)) =
      ok (.Ok none) ↔
    classify (PreClass (σ := σ)) icf (files.val.map headers) = some none := by
  rw [classify_exact _ _ _ _ _ _ _ _ fits]
  simp [classify]

theorem early_return (icf : Bool)
    (off : force icf (files.val.map headers) = false)
    (small : count (files.val.map headers) < 8192) :
    classify_all par storage files discarded debug scripts naming (force icf (files.val.map headers)) =
      ok (.Ok none) := by
  have width : 8192 ≤ Std.Usize.max := by scalar_tac
  exact (classify_exact _ _ _ _ _ _ _ _ (by omega)).mpr ⟨off,small⟩

#print axioms implements_skip
#print axioms early_return
#print axioms production
#print axioms population
#print axioms totals
#print axioms classify_exact

end LinkReference.Equivalence.DriverEarlyClassify
