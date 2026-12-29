import DriverImageEdges

namespace LinkReference.Equivalence.DriverImageEdges.Tests
open LinkRoutes SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The value 1 is specific to adjacent pilot contributions. A backward
reference exercises all four octets and the signed decode. -/
theorem distances (a : Nat) :
    delta a (a+8) = 1 ∧ delta (a+8) a = -15 ∧
    (encoded (delta (a+8) a)).data.toList = [241,255,255,255] := by
  have back : delta (a+8) a = -15 := by unfold delta; omega
  rw [back]
  exact ⟨by unfold delta; omega,rfl,rfl⟩

/-- A later write immediately after the word is allowed. Overwriting
just its high byte defeats both separation and signed readback. -/
theorem overwrite :
    Separate 3 [(7,255)] ∧ ¬ Separate 3 [(6,255)] ∧
    DriverPatchRead.signed (write (zeros 8)
      (DriverWriters.emit 3 (encoded 1).data.toList ++ [(6,255)])) 3 = -16777215 := by
  refine ⟨?_,fun h => ?_,by decide +kernel⟩
  · simp [Separate]
  · have := h _ List.mem_cons_self
    simp at this

/-- A bad linker-defined boundary fails even with unchanged file bytes. -/
theorem truncated {l : Placement} (f : File)
    (caller : l.places.base[(0,1)]? = some l.caller)
    (bad : l.places.edge["_etext"]? = some (l.caller+7)) :
    (placed l f).edges = false := by
  let c := placed l f
  have m : (0,l.caller) ∈ c.present := by
    apply List.mem_filterMap.mpr
    have len : pilot.atoms.size = 6 := by kernel_rfl
    refine ⟨0,List.mem_range.mpr (show 0 < pilot.atoms.size by rw [len]; decide),?_⟩
    change (l.places.base[key 0]?).map (0,·) = _
    rw [show key 0 = (0,1) by kernel_rfl]
    rw [caller]; rfl
  apply Bool.eq_false_iff.mpr
  intro good
  have row := List.all_eq_true.mp good _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr bad)
  have check := List.all_eq_true.mp row _ m
  change ((part 0).size == 0 || !Case.whole (part 0) ||
    (!(part 0).code || decide (l.caller+(part 0).size ≤ l.caller+7)) &&
      (!false || decide (l.caller+7 ≤ l.caller))) = true at check
  rw [show (part 0).size = 8 by kernel_rfl,show Case.whole (part 0) = true by kernel_rfl,
    show (part 0).code = true by kernel_rfl] at check
  simp at check

#print axioms distances
#print axioms overwrite
#print axioms truncated
end LinkReference.Equivalence.DriverImageEdges.Tests
