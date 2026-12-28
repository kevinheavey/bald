import DriverPostEdit
import DriverPcMetadataJoin
import DriverDiagnoseJoin

/-! Consume the resolution delivered by diagnosis. The diagnostic
writeback can supply *any* file_globals. These calls describe the
two established projections when given that resolution, leaving
intervening passes to their respective callers. -/
namespace LinkReference.Equivalence.DriverCommonBridge
open Aeneas Aeneas.Std Aeneas.Control Control_bald_elf_finish
open bald_undefined_diagnose DriverProductionRefusal DriverDiagnoseJoin
open DriverPositiveExample DriverPostEdit DriverPcCombine
open bald_args_types.bald_args_elf (OutputKind)
abbrev BoundResolution (δ : Type) [bald_undefined_diagnose.Foreign δ] :=
  bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)

variable {δ : Type} [bald_undefined_diagnose.Foreign δ]

def Uses (j : Job δ) (r : BoundResolution δ) : Prop :=
  r.has_common = pcCommon ∧
  (∀ {o ps}, DriverPcHosts.Run PC.program o ps → ∀ pre force,
    let call := DriverPcCombine.run o ps o.secs.val.length pre force pcMerge r.has_common []
    call = some (emptyResult o ps 3) ∧
    call.bind DriverPcMetadataJoin.marked =
      some (emptyResult o ps 3,[],DriverPcMetadata.absent)) ∧
  (∀ {α : Type} (before : String → α) (force noDefine : Bool),
    let input := live j.args.gc_sections j.args.ld_lld r.has_common
      (isRel .Executable) force noDefine
    let pcs := route (isRel .Executable) force noDefine
    OutputKind.is_relocatable .Executable = .ok false ∧
    guards input = negatives ∧
    (∀ trace, Returns fn_postEdit (view input (guards input)) trace ↔ trace = pcs) ∧
    handoff before pcs = some (roots.map before ++ [before (localName 503)]))

theorem uses {j : Job δ} {q : Path δ} {restored : BoundResolution δ}
    (outcome : Outcome q j restored) (gnu : j.args.ld_lld = false)
    (gc : j.args.gc_sections = false) (later : BoundResolution δ) :
    Uses (actual j restored) {restored with file_globals := later.file_globals} := by
  have same := outcome.common.trans pc_inputs.2.symm
  refine ⟨same,?_,?_⟩
  · intro o ps host pre force
    dsimp only
    rw [same]
    have h := DriverPcMetadataJoin.through host pre force
    exact ⟨h.1,h.2.2⟩
  · intro α before force noDefine
    exact no_edit before .Executable force noDefine gc gnu outcome.common

#print axioms uses
end LinkReference.Equivalence.DriverCommonBridge
