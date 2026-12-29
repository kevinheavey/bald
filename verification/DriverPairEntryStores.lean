import Std

/-! The unswept value slice in collect_global_records. Chunks can run
in either order. A successful ordinary write needs no assumptions on
the old slot or on the values written by other iterations. -/
namespace DriverPairEntry

/-- Project writes of resolved words to the GlobalValues slice. -/
def stores (old : List UInt64) (writes : List (Nat × UInt64)) : List UInt64 :=
  writes.foldl (fun xs w => xs.set w.1 w.2) old

/-- The actual slot is in range and receives a write. All stores to it
come from its own call, even if the trace includes a repeated store. -/
theorem stored {old : List UInt64} {writes : List (Nat × UInt64)} {i : Nat} {v : UInt64}
    (room : i < old.length) (hit : (i,v) ∈ writes)
    (same : ∀ w, (i,w) ∈ writes → w = v) :
    (stores old writes)[i]? = some v := by
  suffices ∀ xs : List UInt64, i < xs.length →
      ((i,v) ∈ writes ∨ xs[i]? = some v) → (stores xs writes)[i]? = some v from
    this old room (.inl hit)
  clear hit room old
  induction writes with
  | nil => simp [stores]
  | cons w ws ih =>
    obtain ⟨j,y⟩ := w
    intro xs lt touched
    apply ih (fun z h => same z (List.mem_cons_of_mem _ h)) (xs.set j y) (by simpa)
    by_cases eq : i = j
    · subst j
      have e := same y (by simp)
      right
      simp [e,lt]
    · simpa [List.mem_cons,eq,Ne.symm eq] using touched

#print axioms stored
end DriverPairEntry
