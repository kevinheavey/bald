import DriverNoDynamicInfoProduction
import DriverNoDynamicInfoExport
import DriverScanSeedsControls

open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open DriverScanSeeds DriverScanSeeds.Controls Scan.Static
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open private LinkReference.Equivalence.DriverScanSeeds.Controls.reads from DriverScanSeedsControls

/-- An actually loaded section with two PC32 rows and a NONE between. -/
theorem active : eligible (input,1#usize,2#usize) := by
  refine ⟨static_input,⟨0#usize,3#usize⟩,rfl,by decide,?_⟩
  intro i lo hi
  have eq : i = 1#usize := UScalar.eq_of_val_eq (by
    change 1 ≤ i.val at lo
    change i.val < 2 at hi
    change i.val = 1
    omega)
  rw [eq]
  exact LinkReference.Equivalence.DriverScanSeeds.Controls.reads

theorem twoOccurrences :
    let r : Ranges ScanHeardWitness.Toy := (input,1#usize,2#usize)
    ∃ ds, List.Forall₂ ran [r,r] ds ∧ ds.length = 2 ∧
      authInputs ds (2^18) (fun _ : Unit => true) = some (false,false) := by
  obtain ⟨ds,runs,h⟩ := scan [(input,1#usize,2#usize),(input,1#usize,2#usize)]
    (by simp [active])
  exact ⟨ds,runs,runs.length_eq.symm,h.inputs _ (by decide) _⟩

/- Replacing the force read at block 54 by a constant must be visible
even with both auth predicates false and no DSOs. -/
open Control_bald_layout_dyn Aeneas.Control in
theorem forceMutation :
    let e := fun k : String => k == "empty"
    let changed := {bool_fn_shape with
      writes := data_fn_shape.withRow 54 [⟨"_119",.use (.bool true)⟩]}
    observed bypass e = some true ∧
      observed (Boolean.project changed metadataRegion) e = some false := by
  decide +kernel

theorem residualControls :
    dynamicGuard (some none) false false = some false ∧
    dynamicGuard (some none) true false = some true ∧
    dynamicGuard (some none) false true = some true ∧
    dynamicGuard (some (some ())) false false = some true := by decide +kernel

#print axioms active
#print axioms twoOccurrences
#print axioms forceMutation
#print axioms residualControls
end LinkReference.Equivalence.DriverNoDynamicInfo
