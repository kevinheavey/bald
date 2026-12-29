import DriverMissingRefusalDisk
import DriverRefusalJobRead
import DriverAliasLater

/-! Read the renamed job from the native bind cursor. The unmodified
caller supplies its loans and policy. Install the three closure calls
and the five later calls without changing the job's data. -/
namespace LinkReference.Equivalence.DriverMissingJob
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverRefusalJob DriverProductionRefusal
open DriverRefusalJoined (project)
open DriverMissingRefusal (selected Evidence)
open DriverProductionRoot.Bald (Types)
open DriverAliasLater (File across sectionFile)
open bald_elf_section_edits.DriverSectionEditsState (ClearGNU)
open bald_script_gc_roots.DriverAliasState (aliasIds)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ α β γ τ ω : Type} [Foreign σ] [bald_script_gc_roots.Foreign α]
  [bald_elf_section_edits.Foreign β] [bald_elf_reserved_symbols.Foreign γ]
  [bald_elf_lto_diagnostics.Foreign τ] [bald_resolve_shard_state.Foreign ω]

structure Site (σ α β γ τ ω : Type) [Foreign σ] [bald_script_gc_roots.Foreign α]
    [bald_elf_section_edits.Foreign β] [bald_elf_reserved_symbols.Foreign γ]
    [bald_elf_lto_diagnostics.Foreign τ] [bald_resolve_shard_state.Foreign ω] where
  caller : Caller σ
  binder : DriverDiagnosedBinder.Entry σ ω
  views : DriverAliasLater.Views σ α β γ
  lto : DriverQuietLto.Views σ τ

variable [bald_elf_lto_diagnostics.Calls τ] (s : Site σ α β γ τ ω) (b : Res σ)

/-- Keep the cold continuations of the supplied closure. Neither is
needed for the no-script GNU path without COMMON. -/
noncomputable def installed (script : s.caller.script = none) : Caller σ :=
  let q := s.caller.path
  { s.caller with
    path := DriverDiagnosedBinder.pathFor s.binder
      (DriverAliasLater.install s.views s.lto q) (s.caller.job b) script
      q.finish.default_bounds q.finish.apply_common_provides }

/-- Facts about the input options, exported alias IDs and the two
borrowed objects. No mutable call returns or write footprints. -/
structure Inputs : Prop where
  required : s.caller.path.elf.dynamic.require_defined.val = []
  empty : s.caller.path.elf.dynamic.defsym_aliases.val = []
  exported : aliasIds s.caller.path.elf.dynamic.defsym_aliases.deref = ok b.defsym_aliases
  clear : b.has_common = false
  files : ∃ a d : File σ, s.caller.files.val = [a,d] ∧ a.e_machine = 62#u16 ∧
    (s.views.features a.section_features).val % 2 = 0 ∧
    (s.views.features d.section_features).val % 2 = 0

variable {μ : Type} [SharedTypes.Foreign μ] {p : BaldStage.Program μ}

theorem restored (h : Inputs s b) (same : Projection p (s.caller.job b))
    (pair : DriverRefusalWeak.ResultForPair p (s.caller.job b))
    (off : p.settings.gc = false) (script : s.caller.script = none) :
    Before (installed s b script) b b b := by
  obtain ⟨row⟩ := pair.missing
  obtain ⟨a,d,files,machine,left,right⟩ := h.files
  have clear : ClearGNU (across (sectionFile s.views) s.caller.files) := by
    simp [ClearGNU,across,files,sectionFile,left,right]
  have later := DriverAliasLater.later s.views s.lto s.caller.path (s.caller.job b)
    h.required h.empty h.exported row.strict.gnu script (.inr clear) a
    (by change s.caller.files.val.head? = _; rw [files]; rfl) machine
  have prior := DriverDiagnosedBinder.earlier s.binder
    (DriverAliasLater.install s.views s.lto s.caller.path) (s.caller.job b) b b
    later h.clear s.caller.path.finish.default_bounds s.caller.path.finish.apply_common_provides
  have final : s.caller.relocatable = false := row.strict.final
  have exe : (s.caller.shared && !s.caller.relocatable) = false := same.exe
  refine ⟨prior,?_,same.fixed,final,same.gc.trans off⟩
  change s.caller.shared = false
  simpa [final] using exe

variable {i : BaldStage.Inner} {ε G P R D L : Type}
  (r : DriverProductionObserve.Native (Types i μ) ε G P R D L)
  (site : P → Site σ α β γ τ ω) (resolution : R → Res σ) (pop : P)

/-- The selector is fixed before the success arm is opened. It has no
argument for a witness resolution, separate restored state or job. -/
noncomputable def lookup (p : BaldStage.Program μ) : Option (Job σ) := by
  classical
  exact do
    let a ← (r.bind pop).toOption
    let c := site pop
    if h : c.caller.script = none then
      pick (installed c (resolution a) h) (resolution a) p
    else none

/-- Before any diagnostic execution, the projected mutable calls return
the entire resolution at this successful bind. The stage lookup reads
that same job, including fields absent from the compared columns. -/
theorem atCursor {a : R} {g : G} (bound : r.bind pop = .ok a)
    (inputs : Inputs (site pop) (resolution a)) (off : (r.settings g).gc = false)
    (same : Projection (project i (selected r g pop a)) ((site pop).caller.job (resolution a)))
    (pair : DriverRefusalWeak.ResultForPair (project i (selected r g pop a))
      ((site pop).caller.job (resolution a))) :
    let b := resolution a
    let j := (site pop).caller.job b
    lookup r site resolution pop (project i (selected r g pop a)) = some j ∧
    ∃ script : (site pop).caller.script = none,
      let c := installed (site pop) b script
      Before c b b b ∧ DriverResolutionState.fromBinder c.path.allocate c.path.print
        c.path.finish c.path.sites j.args b = some b := by
  obtain ⟨row⟩ := pair.missing
  have script : (site pop).caller.script = none := row.strict.script
  have prior := restored (site pop) (resolution a) inputs same pair off script
  refine ⟨?_,script,prior,(measured prior).2.2.2.1⟩
  simp only [lookup,bound,Except.toOption,Option.bind_eq_bind,Option.bind_some,dite_eq_left script]
  exact found prior same

variable {ρ : Type} [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  [Calls σ] {reader : DriverReadJoin.Reader ρ μ} {g : G}

/-- Supply exactly the jobs premise of DriverMissingRefusal.disk. Keep
the independent row, table and execution obligations on the original
loans at this cursor. The early-name policy remains an input. -/
theorem jobs
    (inputs : ∀ a, r.bind pop = .ok a → Inputs (site pop) (resolution a))
    (off : (r.settings g).gc = false)
    (rows : ∀ a, r.bind pop = .ok a →
      let x := project i (selected r g pop a)
      let j := (site pop).caller.job (resolution a)
      DriverRefusalWeak.ResultForPair x j ∧ DriverRefusalReturns.Work j ∧
      DriverRefusalReturns.Primitives j ∧
      ∃ access : DriverRefusalRows.Access σ,
        DriverRefusalRows.Handoff reader access x j ∧ DriverRefusalReturns.Tables j access) :
    ∀ a, r.bind pop = .ok a →
      ∃ j, Evidence (lookup r site resolution pop) reader (selected r g pop a) j := by
  intro a bound
  obtain ⟨pair,work,primitives,access,handoff,tables⟩ := rows a bound
  have hit := (atCursor r site resolution pop bound (inputs a bound) off handoff.same pair).1
  exact ⟨_,hit,pair,work,primitives,rfl,access,handoff,tables⟩

#print axioms restored
#print axioms atCursor
#print axioms jobs
end LinkReference.Equivalence.DriverMissingJob
