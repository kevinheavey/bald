import DriverInputBounds
import SystemExampleReadSecond

/-! Use the two decoded regular objects of `SystemExample.read_a` and
`SystemExample.read_b`. Select code, initialized data and NOBITS by their
original section numbers, without running a placement algorithm. -/
namespace SystemLink.Stages.DriverInputBounds.Examples
open Meaning SystemExample LinkShared.Run

private noncomputable def sample : Selection :=
  { options := {output := "out", kind := .exec, fixed := true}
    link := {source := {files := #[a,b]}, bases := #[]}
    atoms := #[⟨0,a.sections[1]!⟩, ⟨1,b.sections[2]!⟩, ⟨0,a.sections[3]!⟩] }

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem inputs : Regular sample (2^21) (2^20) := by
  unfold sample a b
  rw [one_is, two_is]
  constructor <;> decide +kernel

private theorem size : bytes sample = 1104 := by
  unfold sample a b
  rw [one_is, two_is]
  decide +kernel

/-- The three one-byte sections each have alignment one. -/
theorem plain :
    let x := LayoutInput.of sample (fun _ => true) false [] []
    x.load = 6 ∧ x.parts.length = 3 := by decide +kernel

/-- Drop the BSS. Include one property note and one linker-defined name. -/
theorem filtered :
    let x := LayoutInput.of sample (fun s => s.2 != 3) false [⟨.properties,32,8⟩] ["_end"]
    x.load = 44 ∧ x.parts.length + x.extras.length + x.names.length = 4 := by decide +kernel

theorem applies (kept : Section → Bool) :
    let x := LayoutInput.of sample kept false [⟨.properties,32,8⟩] ["_end"]
    x.load < 2^40 ∧ x.parts.length + x.extras.length + x.names.length < 2^31 :=
  bounds inputs (by rw [size]; decide) kept false [⟨.properties,32,8⟩] ["_end"] (by decide) (by simp) (by decide)

-- A larger edited section cannot use the original section's budget.
example : within {sample with atoms := #[⟨0,{a.sections[1]! with size := 2}⟩]} 0 = false := by
  decide +kernel

-- File bytes alone cannot protect against either of these two changes.
example : regular {a with sections := #[{a.sections[3]! with size := 2^21 + 1}]} (2^21) (2^20) = false := by
  unfold a
  rw [one_is]
  decide +kernel

example : regular {b with sections := #[{b.sections[2]! with align := 2^21}]} (2^21) (2^20) = false := by
  unfold b
  rw [two_is]
  decide +kernel

example : ¬ Regular {sample with atoms := #[sample.atoms[0]!,sample.atoms[0]!]} (2^21) (2^20) := by
  intro h
  have d := h.distinct
  revert d
  decide +kernel

end SystemLink.Stages.DriverInputBounds.Examples
