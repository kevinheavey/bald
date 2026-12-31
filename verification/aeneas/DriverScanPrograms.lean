import DriverScanProgramsBinding
import DriverScanProgramsGNU
import DriverScanProgramsResult

/-! Direct GNU programs at the first fixed-address scan. The driver
supplies the successful selection. The binding interface below is local
to its returned tables. It makes no assertion about any job, scanner
flag bit, interposition, or section read. -/
open Aeneas Aeneas.Std Result ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverProductionRoot.Bald
open DriverGnuDomain (Domain argv)
attribute [local instance high] scannerView

variable {σ : Type} [bald_reloc_scan_x86_64.Foreign σ]
  {β γ : Type} [bald_resolve_assign.Foreign β] [bald_resolve_assign.Calls β]
  [bald_resolve_walk.Foreign γ]

/-- The parallel phase-one slot allocation and the export from Resolution
to BaldStage.Binding are outside the settlement extraction. Keep the
allocation extent even when the shard walks visit no symbol in a file. -/
structure Returned (β γ : Type) [bald_resolve_assign.Foreign β] [bald_resolve_assign.Calls β]
    [bald_resolve_walk.Foreign γ] (s : Plan σ) (us : List (BaldStage.Parsed σ))
    (b : BaldStage.Binding σ) : Prop where
  finish : Finished β γ b
  globals : s.res.globals.val = b.globals
  numbers : s.res.file_globals.val.map (·.val) = b.files
  slots : List.Forall₂ (fun u row =>
    row.val.length = u.file.symbols.val.length - min u.file.first_global.val u.file.symbols.val.length)
    us s.res.file_globals.val

variable {s : Plan σ} {p : BaldStage.Program σ}

theorem Returned.columns (h : Returned β γ s p.files p.binding)
    (placements : s.targets.val.length = p.files.length) (few : p.files.length ≤ 64) :
    Columns p s := by
  refine ⟨h.globals,h.numbers,?_,placements,by omega⟩
  rw [← h.numbers,List.forall₂_map_right_iff]
  exact h.slots

variable {ρ α : Type} [bald_reloc.Foreign ρ]
  [bald_input_parse.Foreign α] [bald_input_parse.Calls α]
  {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)}
  [bald_reloc_scan_x86_64.Calls σ]

/-- Direct interface for an ordered batch. Only section readers remain
per job. Prepared.production consumes this result on the same program. -/
theorem prepare_scan {xs : List BaldStage.Given}
    (layouts : bald_input_parse.Layouts α) (parsed : Ordered α p s xs)
    (raw : ∀ x ∈ xs, DriverGnuDomain.regular x.bytes = true)
    (few : p.files.length ≤ 64) (returned : Returned β γ s p.files p.binding)
    (placements : s.targets.val.length = p.files.length)
    (flags : Built ρ s files res) (reads : Sections p s) :
    Prepared p s := by
  have c := returned.columns placements few
  exact ⟨c,flagLength c flags,schedule c flags (definitions returned.finish) layouts parsed raw reads⟩

variable [Quiet α] [QuietTables α] [QuietClasses α]
  {r : DriverReadJoin.Reader α σ} {i : BaldStage.Inner} {disk : CoreLink.Files}
  {strip : Bool} {paths : List String}

/-- Recover the ordered parse, file-count bound and actual bind success
from LinkRoutes. The return contract concerns only the binding invocation
on these selected objects. No premise about a separately selected program. -/
theorem fromDriver (settings : LinkReference.Command.State → BaldStage.Settings)
    (laws : DriverReadJoin.Contracts r) (decode : Function.LeftInverse s.decode r.views.symbols)
    (tail : LinkRoutes.Calls (Types i σ))
    (domain : Domain disk (argv strip paths)) (ready : DriverReadJoin.Ready disk paths)
    {q : DriverProductionRoot.Program (Types i σ)}
    (run : LinkRoutes.Stage.inputs (production (DriverReadJoin.source r (DriverReadJoin.command settings)) tail)
      disk (argv strip paths) = some q)
    (binding : ∀ b, LinkRoutes.Stage.bind tail (asBald q).settings (asBald q).files = some b →
      Returned β γ s (asBald q).files b)
    (placements : s.targets.val.length = paths.length)
    (flags : Built ρ s files res) (reads : Sections (asBald q) s) :
    (asBald q).files ≠ [] ∧ Prepared (asBald q) s ∧ Produces (asBald q) s := by
  obtain ⟨len,ne,few,bound,_,parsed,raw⟩ := loaded settings laws decode tail domain ready run
  have h := prepare_scan laws.layouts parsed raw few (binding _ bound) (placements.trans len.symm) flags reads
  exact ⟨ne,h,h.production⟩

#print axioms Returned.columns
#print axioms prepare_scan
#print axioms fromDriver
end LinkReference.Equivalence.DriverScanPrograms
