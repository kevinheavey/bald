import DriverStartArrayPairLayout
import DriverPositiveExample

namespace LinkReference.Equivalence.DriverPositiveExample.PC
open SystemLink.Meaning DriverStartArrayPair
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- The real cross-object use. Compute only the input and boundary facts,
without using the example's computed constructors, applied or word checks. -/
theorem startupPair :
    referenceFor (.driver "ld.bfd") files args = some own ∧
    File.open own places.startup = .ok opened ∧
    let c : Case := ⟨program.grown [],ofLayout image program view own,opened⟩
    Delivers Stage.tables c ∧ Delivers Stage.contents c := by
  refine ⟨bfd.2.1,opens_own,?_⟩
  dsimp only
  rw [layout_same,case_is]
  have h : Pair case := by
    refine fromImage (x := image) (p := program) (v := view) (b := own) layout_same.symm
      image_options.symm ?_ ?_ opens_own ?_ ?_ (.inl (DriverOwesJoin.emptyArrays ?_)) ?_
    · rw [image_options]; decide_cbv
    · kernel_rfl
    · decide_cbv
    · decide_cbv
    · decide_cbv
    · have noRela : image.layout.size ".rela.plt" = 0 := by decide_cbv
      exact fun ne => (ne noRela).elim
  exact h.delivers ⟨ok_sections,ok_routines,ok_edges,ok_slots,ok_featured,ok_resolvers,ok_guarded⟩

#print axioms startupPair
end LinkReference.Equivalence.DriverPositiveExample.PC
