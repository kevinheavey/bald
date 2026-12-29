import DriverCallerGatherTrace

namespace LinkReference.Equivalence.DriverCallerGather.Controls
open DriverShardPrep (Scatter)

/-- The last shard begins after a lower route, and the two equal
routes keep their original symbol order. Start from stale symbols. -/
theorem collision (old : Symbols) :
    (collect 4 [15,0,15] old).slice 0 = [some 5] ∧
    (collect 4 [15,0,15] old).slice 1 = [] ∧
    (collect 4 [15,0,15] old).slice 15 = [some 4,some 6] := by
  have w := writes 4 [15,0,15] old
  exact ⟨w.exactSlice 0 (by decide),w.exactSlice 1 (by decide),w.exactSlice 15 (by decide)⟩

theorem localRejected {out : Scatter} (run : Trace out 1 [15,15]) :
    some 0 ∉ out.slice 15 ∧ out.slice 15 ≠ [some 2,some 1] ∧
      out.slice 15 ≠ [some 1] := by
  have w := run.writes (by simp)
  rw [w.exactSlice 15 (by decide)]
  decide

theorem staleCursor {out : Scatter} (miss : out.offset 16 = out.offset 15 + 1) :
    ¬ Trace out 1 [15,15] := by
  intro h
  have eq := (h.writes (by simp)).count 15 (by decide)
  change out.offset 16 = out.offset 15 + 2 at eq
  omega

theorem wrongStore {out : Scatter} (lost : out.symbol (out.offset 7) ≠ some 2) :
    ¬ Trace out 1 [12,7] := by
  intro h
  exact lost ((h.writes (by simp)).put 1 7 rfl)

#print axioms collision
#print axioms localRejected
#print axioms staleCursor
#print axioms wrongStore
end LinkReference.Equivalence.DriverCallerGather.Controls
