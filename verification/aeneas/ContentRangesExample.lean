import ContentPlaced
import Evaluate

/-! Two inputs of four bytes, which fill an output section of 8 bytes at offset 16 of a file of 24 bytes. -/
open Aeneas Aeneas.Std Result bald_output_content_validate bald_output_apply_types
open bald_layout_merge_types (OutputSection)
namespace ContentRangesExample
open ContentRanges

instance : Foreign Unit := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
instance : ForeignCalls Unit := ⟨fun _ _ => ok (.Err ()), fun _ _ => ok 0#u64⟩

def one : Job := ⟨⟨0#u32, 0#u32⟩, ⟨16#usize, 4#usize⟩, 0x400010#u64⟩
def two : Job := ⟨⟨0#u32, 1#u32⟩, ⟨20#usize, 4#usize⟩, 0x400014#u64⟩
def jobs : Slice Job := .from [one,two] (by simp; scalar_tac)
def spans : Slice JobSpan := .from [⟨0#u32, 0#u32, 2#u32⟩] (by simp; scalar_tac)
def output : OutputSection (σ := Unit) :=
  ⟨.from [] (by simp), 2#u64, 1#u32, none, 1#u64, 8#u64, 0#u64, 0x400010#u64, 0x400010#u64, 16#u64, 0#u16, 0#u16, (), false, (), ()⟩
def outputs : Slice (OutputSection (σ := Unit)) := .from [output] (by simp; scalar_tac)

theorem listed : jobs.val = [one,two] := Slice.from_val _ _
theorem whole : Whole jobs := by
  intro j mem
  rw [listed] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> (simp only [stop,one,two]; simp; scalar_tac)

/-- So few jobs are checked one after the other. -/
theorem few : PARALLEL_JOBS = ok 8192#usize := by
  obtain ⟨w,run⟩ := size_ok
  have wide : (13#i32 : Std.I32).toNat < UScalarTy.Usize.numBits := by simp; cases System.Platform.numBits_eq <;> simp_all
  unfold PARALLEL_JOBS
  rw [Straight.shl (t := .Usize) 1#usize 13#i32 ⟨by decide,wide⟩]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have shifted : (1#System.Platform.numBits <<< 13).toNat = 8192 := by cases System.Platform.numBits_eq <;> rename_i h <;> rw [h] <;> decide
  have one_ : (1#usize).bv = 1#System.Platform.numBits := BitVec.eq_of_toNat_eq (by simp)
  exact (congrArg (fun b : BitVec System.Platform.numBits => (b <<< 13).toNat) one_).trans shifted

run_def ranges : validate_jobs (σ := Unit) .alone jobs none 24#usize using few
run_def held : validate_spans (σ := Unit) .alone jobs spans outputs 24#usize using few

/-- **Bald accepts these places**, so byte 21 has one job, and the second job lies in the section. -/
theorem jobs_accepted :
    Apart jobs.val 24 ∧ (∀ k j, jobs.val[k]? = some j → j.output.start.val ≤ 21 ∧ 21 < stop j → k = 1) ∧ Placed spans.val outputs.val 24 1 two := by
  have apart := jobs_apart .alone jobs none 24#usize whole ranges_run
  refine ⟨apart,fun k j at_ inside => one_job apart at_ (b := 1) (j' := two) (by rw [listed]; rfl) inside (by decide),?_⟩
  exact jobs_placed .alone jobs whole spans outputs 24#usize held_run 1 two (by rw [listed]; rfl)

/-- The jobs that Bald makes for the two places. -/
theorem places_apart : ∃ j j', placed_job ⟨0#u32, 0#u32⟩ 0#u64 4#u64 output ⟨24#usize⟩ = ok (.Ok j) ∧
    placed_job ⟨0#u32, 1#u32⟩ 4#u64 4#u64 output ⟨24#usize⟩ = ok (.Ok j') ∧ (stop j ≤ j'.output.start.val ∨ stop j' ≤ j.output.start.val) := by
  have a : placed_job ⟨0#u32, 0#u32⟩ 0#u64 4#u64 output ⟨24#usize⟩ = ok (.Ok one) := by run_ok
  have b : placed_job ⟨0#u32, 1#u32⟩ 4#u64 4#u64 output ⟨24#usize⟩ = ok (.Ok two) := by run_ok
  exact ⟨one,two,a,b,ContentPlaced.placed_apart a b (.inl (by decide))⟩

#print axioms jobs_accepted
#print axioms places_apart
end ContentRangesExample
