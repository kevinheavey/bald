import DriverPositiveExampleInput
import DriverPositiveExampleHealth

/-! Check object tables on the actual bytes, before any linker edits. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def valid (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => clean b f && loadedTargets f

theorem valid_sound {b} (h : valid b = true) : Healthy b := by
  unfold valid at h
  split at h
  · cases h
  · rename_i f e
    exact ⟨f,e,by simpa using h⟩

-- Expose the byte reads under the parser and section checks, including
-- partially applied functions passed to mapM and all. Use the checked
-- digits before exposing the literal for the remaining array operations.
open Relr.Elf Relr.Elf.Objects in
local macro "check_object " bytes:term:max size:term:max literal:term:max : tactic =>
  `(tactic| (
    apply valid_sound
    delta valid readInfoAs readInfoFor readSection indexedSymbols indexedSymbol
      resolveIndex readSymbol indexTable directoryEncoding sectionCount sectionNames
      clean fine headerField closed number nameAt stringAt label filled StaticRelocations.row
    simp only [funext $bytes, ($size)]
    rw [($literal)]
    decide +kernel))

theorem original : Healthy LinkShared.Run.one := by
  check_object LinkShared.Run.one_bytes LinkShared.Run.one_size LinkShared.Run.one_is

theorem other : Healthy LinkShared.Run.two := by
  check_object LinkShared.Run.two_bytes LinkShared.Run.two_size LinkShared.Run.two_is

theorem relocated : Healthy PC.one := by
  check_object PC.one_bytes PC.one_size PC.one_is

end LinkReference.Equivalence.DriverPositiveExample
