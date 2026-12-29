import DriverImageSlotsInventory

/-! Controls for the direct pair and the raw table projection. -/
namespace LinkReference.Equivalence.DriverImageSlots.Tests
open SystemLink SystemLink.Meaning SystemLink.Stages DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A spurious native request cannot produce the zero inventory, even
if the decoder maps all entries to the same key. -/
theorem nonempty {E : Type} (decode : E → SystemLink.Slot × SystemLink.Key) (e : E) (es : List E) :
    inventory decode (e :: es) ≠ {} := by
  have retains (s : Std.HashSet (SystemLink.Slot × SystemLink.Key)) (mem : decode e ∈ s) (xs : List E) :
      decode e ∈ xs.foldl (fun words x => words.insert (decode x)) s := by
    induction xs generalizing s with
    | nil => exact mem
    | cons x xs ih => exact ih _ (by simp [mem])
  have mem : decode e ∈ (inventory decode (e :: es)).words :=
    retains (({} : Std.HashSet (SystemLink.Slot × SystemLink.Key)).insert (decode e)) (by simp) es
  intro eq
  rw [eq] at mem
  exact Std.HashSet.not_mem_empty mem

/-- Every actual placement mask works even for arbitrary change bits. -/
theorem direct (changes : Section → Nat → Bool) (w : SystemLink.Meaning.Places)
    {extra} (allowed : PC.program.allows extra = true) :
    ({} : Slots).Enough (PC.program.grown extra) changes (fun s => w.base[s]?.isSome) := by
  rw [restored allowed]
  exact fun a mem _ => domain.enough {} changes a mem rfl

theorem noExtra (s : Section) (xs : List Section) :
    PC.program.allows (s :: xs) ≠ true := by
  intro h
  cases Selection.allows_nil h domain.off

#print axioms nonempty
#print axioms direct
#print axioms noExtra
end LinkReference.Equivalence.DriverImageSlots.Tests
