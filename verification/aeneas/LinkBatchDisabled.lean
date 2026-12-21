import LinkBatchGathered

/-! Small links and links that disable keyed numbering have no archive
partition. All sixteen ranges are empty. Neither retained entries nor
table probes influence a label in that case. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 2600000

def noRanges : Keys.Widths := List.replicate 16 0#usize

variable {d : NameData} {r : Request} {j : Job}

theorem never_keyed (d : NameData) (bs : List Nat) : ¬d.Keyed 0#usize bs := by
  simp [NameData.Keyed]
  omega

theorem disabled_route (d : NameData) (bs : List Nat) :
    d.route 0#usize bs = ⟨Keys.shardIndex (d.hash bs),.extra (d.stamp bs)⟩ := by
  by_cases zero : (d.key bs).val = 0
  · simp [NameData.route,NameData.symbol,zero]
  · simp [NameData.route,NameData.symbol,Nat.pos_of_ne_zero zero]

theorem disabled_labels {e : NameData} (hash : d.hash = e.hash) (confirm : d.confirm = e.confirm)
    (r : Request) (j : Job) :
    occurrenceLabels d 0#usize r j = occurrenceLabels e 0#usize r j := by
  apply List.map_congr_left
  intro x _
  simp only [disabled_route,NameData.stamp,hash,confirm]

/-- No assumption on the retained arrays or candidate keys. -/
theorem NameTable.disabled (length : ∀ bs ∈ spellings r j, bs.length < 2^32)
    (identity : ∀ a ∈ spellings r j, ∀ b ∈ spellings r j,
      Keys.shardIndex (d.hash a) = Keys.shardIndex (d.hash b) →
      d.confirm a = d.confirm b → a.length = b.length → a = b)
    (fit : (spellings r j).dedup.length < 2^32)
    (fallback : ∀ x ∈ inputs r j, ∀ y ∈ inputs r j, x.bytes = y.bytes →
      x.weak = y.weak ∨ ∃ defn, lookup j.source.input (key x.bytes) = some defn) :
    NameTable d 0#usize noRanges r j := by
  refine ⟨⟨?_,?_,fun x a y b _ _ => identity x a y b⟩,by simp [noRanges],?_,?_,fit,fallback⟩
  · intro x h
    exact ⟨length _ (List.mem_map_of_mem h),by simp⟩
  · intro x _ _ _ h
    exact False.elim (never_keyed d x h)
  · simp [noRanges,Keys.extent]
  · intro x _ h
    exact False.elim (never_keyed d x h)

end LinkReference.Batch
