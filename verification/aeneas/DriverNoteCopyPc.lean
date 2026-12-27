import DriverNoteCopyProjection
import DriverGnuDomainExamples

namespace DriverNoteCopy
open Aeneas Aeneas.Std Result bald_output_notes DriverHeaderNote
open LinkReference LinkReference.Equivalence DriverGnuDomain DriverPositiveExample BaldStage
open Control_bald_output_content

variable {μ δ : Type} [bald_output_apply_types.Foreign μ] [bald_output_header_layout.Foreign δ]
    (σ : Type) [Foreign σ]

/-- The actual PC32 caller and provider. Use the parsed command and
both physical directories to discharge all note-side conditions. The
binning provenance is upstream of ContentLayout::from_layout. -/
theorem pc {p : BaldStage.Program μ} {a : Layout (δ := δ)} {u v f g}
    (files : p.files = [u,v]) (caller : ReadsTables u PC.first f)
    (callee : ReadsTables v LinkShared.second g)
    (same : SameOptions p.settings (DriverStripParity.state true ["a.o","b.o"]).job)
    (src : Sources DriverRouteEvidence.Witness.args p a) (property size) (out : Image) :
    Control.path fn_project data_fn_project = some Control.operands ∧ Control.Handoff ∧
    ∃ l, fromLayout a property size src.arch = some (ok l) ∧ DriverHeaderNote.Copy a l ∧
      Ordinary l ∧ l.build_id = none ∧
      write_notes (σ := σ) out l a.sections.linker_contents.deref = ok out := by
  have dom : Domain PC.files (argv true ["a.o","b.o"]) := DriverGnuDomain.pc
  have parsed := congrArg (fun q : CoreLink.Snapshot _ => q.run PC.files)
    (DriverStripParity.parsed dom)
  have reads : DirectReads p := by
    intro x mem
    rw [files,List.mem_cons,List.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,_,DriverGnuDomain.caller,caller⟩
    · exact ⟨_,_,DriverGnuDomain.callee,callee⟩
  exact reached σ dom reads (options dom parsed same) src property size out

#print axioms pc
end DriverNoteCopy
