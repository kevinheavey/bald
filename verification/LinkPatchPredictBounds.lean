import LinkPatchPredictProofs

/-! The comparison table and each section length fit the Rust types,
including when the input contains many adjacent relocations. -/
namespace LinkPatch.Predict
open LinkLayout LinkObjects Selection

private theorem windowCount {pos n : Nat} {ws : List Window}
    (safe : valid n pos ws) (positive : ∀ w ∈ ws, w.start < w.stop) :
    pos + ws.length ≤ n := by
  induction ws generalizing pos with
  | nil => simpa [valid] using safe
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at safe
    simp only [List.forall_mem_cons] at positive
    have := ih safe.2 positive.2
    rw [List.length_cons]
    omega

private theorem fits {a p xs} (part : inputPart a p = .ok xs) : xs.length < 2^32 := by
  obtain ⟨_,_,rest⟩ := bind_read part
  split at rest
  · obtain ⟨_,shape,done⟩ := bind_read rest
    cases done
    rw [Relr.Store.read_length]
    exact of_decide_eq_true ((Bool.and_eq_true ..).mp (LinkObjects.checked shape)).2
  · contradiction

theorem extent {a b p policy l s} (made : body a b p policy l = .ok s)
    (safe : valid s.copy.input.length 0 s.copy.windows) :
    s.copy.input.length < 2^32 ∧ s.copy.windows.length ≤ s.copy.input.length := by
  obtain ⟨_,_,rest⟩ := bind_read made
  obtain ⟨_,part,rest⟩ := bind_read rest
  obtain ⟨_,_,done⟩ := bind_read rest
  have enough := windowCount safe
  rw [Nat.zero_add] at enough
  cases done
  refine ⟨fits part,enough ?_⟩
  intro w mem
  obtain ⟨site,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp mem)
  exact Nat.lt_add_of_pos_right (by cases site.kind.form <;> decide)

end LinkPatch.Predict
