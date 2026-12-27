import DriverPostApplyCall
import DriverRouteEvidenceArgs

/-! Projected command boundary at the call in finish_link_expanded. The
Rust arguments here are those after wrap adjustment. Only the fields
read on this path are needed. The reference Job omits three switches.
Keep their values explicit at the Rust boundary. -/
namespace DriverPostApply
open LinkReference
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args j1 stateOf job_)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem pair_flags :
    stateOf.job = j1 ∧ j1.gc = false ∧ j1.finish.icf = none ∧
    j1.kind = .executable ∧ j1.options.flavor = some .gnu ∧
    args.all (fun w => !(w.startsWith "--no-define-common" ||
      w.startsWith "--why-live" || w.startsWith "--print-symbol-counts")) = true := by
  exact ⟨job_, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by decide +kernel⟩

/-- The stripped static pair. Reference fields come from the parsed
job. Rust-only switches are explicit defaults for these literal words.
This does not prove the Rust parser or reachability of the call. -/
noncomputable def pair : Captured where
  no_define_common := false
  shared := decide (j1.kind = .shared)
  relocatable := false
  why_live := []
  gc_sections := j1.gc
  print_symbol_counts := none
  ld_lld := decide (j1.options.flavor = some .lld)
  icf := j1.finish.icf

theorem fresh_pair {F R D : Type} (r : R) (d : D) :
    (atCall pair).executable = true ∧ (atCall pair).lld = false ∧
    (atCall pair).gc = false ∧ applied F pair r d = some ([], r, d) := by
  obtain ⟨_,gc,icf,kind,gnu,_⟩ := pair_flags
  refine ⟨?_,?_,gc,at_apply pair r d rfl rfl rfl icf⟩
  · unfold atCall pair
    rw [kind]
    rfl
  · unfold atCall pair
    rw [gnu]
    rfl

#print axioms pair_flags
#print axioms fresh_pair
end DriverPostApply
