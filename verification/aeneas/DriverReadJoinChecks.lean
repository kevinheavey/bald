import DriverReadJoin
import ObjectWitness
import LinkShared

/-! Kernel checks for the raw domain. No parser execution or materialized
file is used to decide eligibility. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverReadJoin
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def check (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .ok f => DriverProductionParse.ordinary b f && Sample.clean b f
  | .error _ => false

theorem checked {path : String} (short : path.toByteArray.size ≤ Std.U32.max)
    {b : ByteArray} (good : check b = true) : ∃ f, Eligible path b f := by
  unfold check at good
  split at good
  · rename_i f read
    simp only [Bool.and_eq_true] at good
    exact ⟨f,short,read,good.1,Sample.clean_sound good.2⟩
  · cases good

theorem callee : check LinkShared.second = true := by decide +kernel

#print axioms checked
#print axioms callee
end LinkReference.Equivalence.DriverReadJoin
