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

-- Express the recursive string search in terms of the same checked digits as the parser.
private def scan (digit : Nat → Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n+1 => if digit p = 0 then some p else scan digit (p+1) n

private theorem terminator_eq (b : ByteArray) :
    Relr.Elf.terminator b = scan (Relr.Elf.bytes b) := by
  funext p n
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Relr.Elf.terminator,scan,ih]

-- Expose the byte reads under the parser and section checks, including
-- partially applied functions passed to mapM and all. Use the packed
-- digits for section extracts too, so the input arrays can stay opaque.
open Relr.Elf Relr.Elf.Objects in
local macro "check_object " bytes:term:max size:term:max : tactic =>
  `(tactic| (
    apply valid_sound
    delta valid readInfoAs readInfoFor readSection indexedSymbols indexedSymbol
      resolveIndex readSymbol indexTable directoryEncoding sectionCount sectionNames
      clean fine headerField closed number nameAt stringAt label filled
      StaticRelocations.records StaticRelocations.row
    simp only [terminator_eq, funext $bytes, SparseFile.number_extract $bytes, ($size)]
    decide +kernel))

theorem original : Healthy LinkShared.Run.one := by
  check_object LinkShared.Run.one_bytes LinkShared.Run.one_size

theorem other : Healthy LinkShared.Run.two := by
  check_object LinkShared.Run.two_bytes LinkShared.Run.two_size

theorem relocated : Healthy PC.one := by
  check_object PC.one_bytes PC.one_size

end LinkReference.Equivalence.DriverPositiveExample
