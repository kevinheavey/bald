import DriverGlobalFlagsExtractRun
import DriverProductionFlagsScan

/-! Replace exactly the built field of DriverProductionFlags.Reached.
The caller still supplies first-scan record wiring, including the borrow
of the returned vector, and the GNU executable switches. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverGlobalFlagsExtract
open DriverProductionFlags DriverScanSeeds

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [bald_reloc_scan_x86_64.Foreign σ]
  {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {r : bald_reloc.bald_resolve_types.Resolution (σ := ρ)}
  {b : BaldStage.Binding σ} {p : Inputs σ}

theorem reached (gnu : p.common.lld = false) (fixed : p.pie = false)
    (exe : p.common.shared = false)
    (binding : r.globals.val.map (fun g => definition g.def) = b.globals.map (fun g => g.def))
    (resolution : p.common.resolution.globals.val = b.globals)
    (size : Fits r.globals.val.length) (ahead : Bool) (dead : Nat → Bool) :
    (∀ n < r.globals.val.length, SafeSlot n) ∧
    (Reached files r b p ↔
      execute files r emptyExports 0#u8 false (!p.options.publish_weak,true) ahead dead =
        ok p.common.global_flags.val) := by
  obtain ⟨safe,same⟩ := serial_built files r p.options.publish_weak ahead dead size p.common.global_flags.val
  exact ⟨safe,fun h => same.mpr h.built,fun h => ⟨gnu,fixed,exe,binding,resolution,same.mp h⟩⟩

#print axioms reached
end LinkReference.Equivalence.DriverGlobalFlagsExtract
