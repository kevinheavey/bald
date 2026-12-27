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

theorem original : Healthy LinkShared.Run.one := by
  rw [LinkShared.Run.one_is]
  exact valid_sound (by decide +kernel)

theorem other : Healthy LinkShared.Run.two := by
  rw [LinkShared.Run.two_is]
  exact valid_sound (by decide +kernel)

theorem relocated : Healthy PC.one := by
  rw [PC.one_is]
  exact valid_sound (by decide +kernel)

end LinkReference.Equivalence.DriverPositiveExample
