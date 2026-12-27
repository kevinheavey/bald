import DriverMissingNativeCall
import DriverMissingNativeGates
import DriverRefusalReturnsControls
import DriverGnuDomainPositive

/-! Two separate controls. Undo the actual name change on disk and check
the reference answer. At the call boundary, vary the provider rank and
the earlier LTO check independently. This does not construct the binder. -/
namespace LinkReference.Equivalence.DriverMissingNative.Controls
open DriverGnuDomain DriverPositiveExample
open Relr.Elf LinkReference
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def restored : ByteArray := ⟨MissingPair.first.data.set! 160 102⟩

def repaired : CoreLink.Files where
  read path := if path = "a.o" then some restored else
    if path = "b.o" then some LinkShared.second else none

theorem rename :
    bytes PC.first 160 = 102 ∧ bytes MissingPair.first 160 = 103 ∧
    restored = PC.first ∧
    referenceFor inv MissingPair.files DriverFreshExits.argv = none ∧
    referenceFor inv repaired DriverFreshExits.argv = some PC.own := by
  have same : restored = PC.first := by kernel_rfl
  have eq : repaired = PC.files := by unfold repaired; rw [same]; rfl
  rw [eq]
  exact ⟨MissingPair.rename.1,MissingPair.rename.2,same,MissingPair.refused,positive.2.2.1⟩

open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverRefusalJoined.Controls UndefinedCandidatesCases
open private trial from DriverRefusalJoinedControls
attribute [local instance] instCallsUnit_driverRefusalJoinedControls

private def path (accept : Bool) : Path Unit where
  allocate := true
  print := false
  finish := ⟨id,id,id⟩
  sites := ⟨fun _ => some,fun _ => some,
    fun _ shared script r => match shared, script with
      | false, some none => some r
      | _, _ => none,
    fun _ => some, fun _ mask _ => if accept && mask.isNone then some () else none⟩

private def input (provider : Bool) : Job Unit :=
  let j := trial false false
  let s := global 3#u8 0#u32
  let g := global (if provider then 3#u8 else 0#u8) 3#u32
  { j with
    args := {j.args with gc_sections := false}
    res := { j.res with globals := alloc.vec.Vec.from [s,g,s,s,s,s] (by scalar_tac) } }

private def answer (accept provider : Bool) : Option Bool := do
  let j := input provider
  let result ← invoke (path accept) j j.res
  match DriverProductionRefusal.inspect result with
  | .returned (.error _) => some false
  | .returned (.ok _) => some true
  | _ => none

#guard answer true false == some false
#guard answer true true == some true
#guard (answer false false).isNone
#guard (answer false true).isNone

#print axioms rename
end LinkReference.Equivalence.DriverMissingNative.Controls
