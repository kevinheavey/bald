import MachoThunk

/-! Which branches need a thunk. -/
open Aeneas Aeneas.Std Result bald_macho_thunks
namespace MachoThunkReachExample

/-- A `bl` at 0x1000 reaches 0x2000. The first address beyond 128 MB needs a thunk. -/
theorem reached : direct 0x1000#u64 0x2000#u64 = ok true ∧ direct 0x1000#u64 0x8001000#u64 = ok false := by
  obtain ⟨b,run,is⟩ := MachoThunk.direct_iff 0x1000#u64 0x2000#u64 0x94000000 (by decide)
  obtain ⟨b',run',is'⟩ := MachoThunk.direct_iff 0x1000#u64 0x8001000#u64 0x94000000 (by decide)
  refine ⟨by rw [run,is.mpr ⟨_,rfl⟩],?_⟩
  cases b' with
  | false => exact run'
  | true => obtain ⟨v,h⟩ := is'.mp rfl; cases h

#print axioms reached

end MachoThunkReachExample
