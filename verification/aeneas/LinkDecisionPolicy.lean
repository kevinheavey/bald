import LinkDecisionInputs

/-! Run the translated comparison dispatcher with the two checked
scans. The result includes every offset and byte of a Gaps reply.
There is no assumption about which branch the dispatcher chose. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result

def run (p : Request) :=
  @PatchPolicy.bald_input_patch_compare.compare_output scans p.view p.sec p.data (some p.region) none p.prior

variable {p : Request} {n : Std.Usize}

private theorem model (r : Ready p n) :
    Decision.decideFor (memory p.prior) (p.source n) =
      let rs := changes (p.job n)
      if rs.isEmpty then .unchanged
      else if !p.sec.executable && 1 < n.val && rs.length ≤ 8
        then .gaps (rs.map (write (p.job n)))
      else .window := by
  have h : (changes (p.job n)).map (write (p.job n)) =
      LinkDelta.changed (memory p.prior) (p.source n).copy.writes :=
    selected (p.job n) r.sorted
  have l : (p.source n).copy.windows.length = n.val := length r.size
  simp only [Decision.decideFor,← h,l,List.isEmpty_map,List.length_map]
  rfl

private theorem one (n : Std.Usize) : n > 1#usize ↔ 1 < n.val := by
  rw [gt_iff_lt,UScalar.lt_equiv]
  simp

set_option maxHeartbeats 1400000

/-- Retain the vector itself. Its three coordinates matter to
validation even when two different slices hold equal bytes. -/
def Exact (j : Job) : PatchPolicy.bald_input_patch_compare.Comparison → Prop
  | .Gaps v => ∃ small, v = vector (changes j) small
  | _ => True

theorem dispatchExact (r : Ready p n) :
    ∃ answer, run p = ok answer ∧
      choice (p.job n) answer = Decision.decideFor (memory p.prior) (p.source n) ∧
      Exact (p.job n) answer := by
  rw [model r]
  simp only [run,PatchPolicy.bald_input_patch_compare.compare_output,r.boolean,bind_ok,core.option.Option.is_none,
    Option.isNone_none,↓reduceIte,r.size,one,r.bounded]
  by_cases cap : (changes (p.job n)).length ≤ 8
  · have fit : (changes (p.job n)).length ≤ Std.Usize.max :=
      cap.trans (by scalar_tac)
    simp only [cap,pack,fit,↓reduceIte,↓reduceDIte,bind_ok,empty,decide_true,Bool.and_true]
    cases p.sec.executable <;> by_cases many : 1 < n.val <;>
      cases (changes (p.job n)).isEmpty <;> simp [many,choice,unpack r.inside,Exact,fit]
  · simp only [cap,↓reduceIte,bind_ok,decide_false,Bool.and_false]
    cases p.sec.executable <;> cases (changes (p.job n)).isEmpty <;> simp [choice,Exact]

theorem dispatch (r : Ready p n) :
    ∃ answer, run p = ok answer ∧
      choice (p.job n) answer = Decision.decideFor (memory p.prior) (p.source n) := by
  obtain ⟨answer,call,h,_⟩ := dispatchExact r
  exact ⟨answer,call,h⟩

end LinkPatch.Scan
#print axioms LinkPatch.Scan.dispatchExact
#print axioms LinkPatch.Scan.dispatch
