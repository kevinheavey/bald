import DriverEagerPopulation

namespace DriverEagerPopulation.Controls

private def calls : Calls Nat where
  select := fun xs => some { live := allLive xs }
  writeExtractionReports := fun live _ => some [live.length]
  commandLineOK := true
  traceReturns := fun xs live => xs.length == live.length
  materializePreIndexed := fun xs live pre =>
    if !pre && live == allLive xs then some ⟨xs, [], List.range xs.length, []⟩ else none
  undefined := [8]

theorem inhabited : Fresh calls [11,7,11] := by
  refine ⟨?_,rfl⟩
  constructor
  · decide
  all_goals first | rfl | exact ⟨[],[3],rfl,rfl⟩

theorem occurrences : prepareLoaded calls [11,7,11] =
    some ⟨[11,7,11], [0,1,2], [], [], none, [], none, [8], none, [3], none⟩ := by
  rfl

-- Unsupported paths must never be mistaken for successful preparations.
theorem rejectReports :
    prepareLoaded { calls with writeExtractionReports := fun _ _ => none } [11,7] = none ∧
    prepareLoaded { calls with commandLineOK := false } [11,7] = none ∧
    prepareLoaded { calls with traceReturns := fun _ _ => false } [11,7] = none ∧
    prepareLoaded { calls with traceInputs := some (1,2) } [11,7] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

private def selected (s : Selection) := prepareLoaded { calls with select := fun _ => some s } [11,7]

theorem rejectOrdering :
    selected { live := [true,true], order := [1] } = none ∧
    selected { live := [true,true], loadAt := [(0,1)] } = none ∧
    selected { live := [true,true], loadOrder := some [0,1] } = none ∧
    prepareLoaded { calls with replayed := true } [11,7] = none ∧
    prepareLoaded { calls with lld := true } [11,7] = none ∧
    prepareLoaded { calls with cacheEnabled := true } [11,7] = none ∧
    reorder [1,0] none 11 0 = none ∧ reorder [0,0] none 11 2 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejectMaterializer :
    prepareLoaded { calls with materializePreIndexed := fun _ _ _ => none } [11,7] = none ∧
    prepareLoaded { calls with materializePreIndexed := fun _ _ _ => some ⟨[11,7], [], [0,2], []⟩ } [11,7] = none ∧
    selected { live := [true,false] } = none :=
  ⟨rfl,rfl,rfl⟩

#print axioms inhabited
#print axioms occurrences
#print axioms rejectReports
#print axioms rejectOrdering
#print axioms rejectMaterializer
end DriverEagerPopulation.Controls
