import DriverPostDispatchRun

namespace DriverPostDispatch
open Aeneas.Control Data Control_bald_elf_finish
open DriverPostEdit (localName)
open DriverPostApply (Captured)
set_option maxRecDepth 32768

private def ordinary : Captured := ⟨false,false,false,[],false,none,false,none⟩
private def globals := [7,11,13]
private def rows : List (Option (List Bool)) := [some [false,true],none]

theorem inhabited :
    toEdit Nat ordinary globals rows =
      some ([[504,505,506,507,508,520]], [], globals, rows) :=
  quiet Nat ordinary globals rows rfl rfl rfl rfl

/-- Distinguish the unproved scope entry and the two unsupported
replay cases from the quiet serial return. -/
theorem boundary :
    run data_fn_postEdit Nat false (none : Option Nat) (none : Option Nat)
        ordinary globals rows = none ∧
    run data_fn_postEdit Nat true (some 3) (none : Option Nat)
        ordinary globals rows = none ∧
    run data_fn_postEdit Nat true (none : Option Nat) (some 4)
        ordinary globals rows = none ∧
    traces fn_postEdit (serialView false) 10 = some [[491,492,502,503,504]] := by
  refine ⟨?_,?_,?_,dispatch_paths false⟩ <;> unfold run <;>
    rw [origins.1, origins.2.2, origins.2.1] <;> kernel_rfl

/-- The query at the Try input must find the actual FnMut return.
Repointing it to the map result cannot supply closure arguments. -/
theorem wrongResult :
    arguments (data_fn_postEdit.withRow 504 [
      ⟨localName 916, .call tryBranch [.move (localName 919) .other]⟩]) = none := by
  kernel_rfl

theorem swapped :
    invoke Nat (captures.set 12 ("&mut " ++ localName 601) |>.set 13 ("&mut " ++ localName 602))
      ordinary globals rows = none := by
  kernel_rfl

theorem differentArgs :
    invoke Nat (captures.set 2 "&(*(*_5).elf)") ordinary globals rows = none := by
  kernel_rfl

theorem activeICF :
    toEdit Nat {ordinary with icf := some true} globals rows = none := by
  unfold toEdit
  rw [absent]
  rfl

#print axioms inhabited
#print axioms boundary
#print axioms wrongResult
#print axioms swapped
#print axioms differentArgs
#print axioms activeICF
end DriverPostDispatch
