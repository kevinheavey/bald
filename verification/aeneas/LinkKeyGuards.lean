import LinkKeyLimit

/-! Each shard has its own assertion. The caller can use the list
of counts for global bases exactly when all workers pass. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 2800000

def guardCount (r : ShardCounts) : Result ShardCounts := do
  let accepted ← localCheck r
  if accepted then ok r else fail .panic

def within (rs : List ShardCounts) : Prop := ∀ r ∈ rs, width r ≤ 2^28

theorem guard_counts (rs : List ShardCounts) (safe : ∀ r ∈ rs, width r < 2^32) :
    (within rs → rs.mapM guardCount = ok rs) ∧ (¬within rs → rs.mapM guardCount = fail .panic) := by
  induction rs with
  | nil => exact ⟨fun _ => rfl,fun h => False.elim (h (by simp [within]))⟩
  | cons r rs ih =>
    obtain ⟨small,more⟩ := List.forall_mem_cons.mp safe
    have guard : guardCount r = if width r ≤ 2^28 then ok r else fail .panic := by
      simp [guardCount,local_check r small]
    rw [List.mapM_cons,guard]
    have both : within (r::rs) ↔ width r ≤ 2^28 ∧ within rs := List.forall_mem_cons
    rw [both]
    by_cases head : width r ≤ 2^28
    · rw [ite_eq_left head,bind_tc_ok]
      constructor
      · intro fit
        rw [(ih more).1 fit.2,bind_tc_ok]
        rfl
      · intro over
        rw [(ih more).2 (fun tail => over ⟨head,tail⟩),bind_tc_fail]
    · rw [ite_eq_right head]
      exact ⟨fun fit => False.elim (head fit.1),fun _ => by rw [bind_tc_fail]⟩

def guardedRanges (s : Slice Std.U8) (qs : List Label) (ns : Widths) :
    Result (List ShardCounts) := do
  let rs ← prepareAll s qs ns
  rs.mapM guardCount

end LinkReference.Keys
