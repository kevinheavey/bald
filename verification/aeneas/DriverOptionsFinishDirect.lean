import DriverOptionsFinish
import DriverOptionsFinishReady

/-! Join the direct parser continuation to the native wrapper. The
intervening driver instructions can change fields outside the indicated
projections. No assumption on the output of either call is required. -/
namespace DriverOptionsFinish
open Aeneas Aeneas.Std Result bald_args
open CommandSteps
open BaldStageCommand (First parts)
open DriverParsedState (parse trace resumed FrontCalls Ops)
open LinkReference.Equivalence.DriverGnuDomain (Domain)
set_option maxHeartbeats 1800000

variable {σ ε : Type} [Foreign σ] {s t : PS σ} {b : CommandOptions.Bald σ}
  {line : Slice Str} {w : bald_args_plain.words.Before (σ := σ)}

/-- Ready observes the view and the build ID. In particular changes to
the PE arguments and emulation choice can be dealt with independently. -/
theorem transfer (r : CommandEnd.Ready s b) (same : view t = view s)
    (build : t.elf_layout.build_id = s.elf_layout.build_id) : CommandEnd.Ready t b := by
  have link := congrArg View.link same
  have dynamic := congrArg View.dynamic same
  refine {
    simple := same.symm ▸ r.simple
    targets := (congrArg View.targets same).trans r.targets
    kept := {
      header := (congrArg View.header same).trans r.kept.header
      magic := (congrArg View.magic same).trans r.kept.magic
      order := (congrArg View.order same).trans r.kept.order
      sections := (congrArg View.sorting same).trans r.kept.sections
      given := (congrArg View.given same).trans r.kept.given
      linker := (congrArg View.linker same).trans r.kept.linker
      hash := (congrArg View.hash same).trans r.kept.hash
      gc := (congrArg View.gc same).trans r.kept.gc
      fini := (congrArg (·.fini) link).trans r.kept.fini
      exports := (congrArg (·.export_dynamic) link).trans r.kept.exports
      exported := (congrArg (·.gc_keep_exported) link).trans r.kept.exported
      unique := (congrArg (·.gnu_unique) link).trans r.kept.unique
      ignored := (congrArg (·.ignore_unresolved) link).trans r.kept.ignored
      required := (congrArg (·.require_defined) dynamic).trans r.kept.required
      legacy := (congrArg (·.legacy_rpath) dynamic).trans r.kept.legacy
      versions := (congrArg (·.no_undefined_version) dynamic).trans r.kept.versions
      audit := (congrArg (·.audit) dynamic).trans r.kept.audit
      depaudit := (congrArg (·.depaudit) dynamic).trans r.kept.depaudit
      filter := (congrArg (·.filter) dynamic).trans r.kept.filter
      auxiliary := (congrArg (·.auxiliary) dynamic).trans r.kept.auxiliary
      wrap := (congrArg (·.wrap) dynamic).trans r.kept.wrap
      excluded := (congrArg (·.exclude_libs) dynamic).trans r.kept.excluded
      binds := (congrArg (·.bsymbolic) dynamic).trans r.kept.binds
      symbolic := (congrArg (·.dynamic_list_symbolic) dynamic).trans r.kept.symbolic
      data := (congrArg (·.dynamic_data) dynamic).trans r.kept.data
      aliases := (congrArg (·.defsym_aliases) dynamic).trans r.kept.aliases }
    z := (congrArg View.z same).trans r.z
    reports := (congrArg View.reports same).trans r.reports
    undefined := (congrArg (·.undefined) dynamic).trans r.undefined
    values := (congrArg (·.defsyms.val) dynamic).trans r.values
    explicit := (congrArg View.explicit same).trans r.explicit
    build := build.trans r.build
    mode := (congrArg View.mode same).trans r.mode
    soname := (congrArg View.soname same).trans r.soname
    entry := (congrArg View.entry same).trans r.entry
    init := (congrArg View.init same).trans r.init
    paths := (congrArg View.paths same).trans r.paths
    base := (congrArg View.base same).trans r.base
    fatal := (congrArg View.fatal same).trans r.fatal
    hidden := (congrArg View.hidden same).trans r.hidden }

/-- Only the fields read before the non-relocatable return. -/
structure AtCall (u a : PS σ) : Prop where
  roots : a.macho.syslibroot = u.macho.syslibroot
  ld64 : a.macho.ld64_syntax = u.macho.ld64_syntax
  output : a.macho.output_option = u.macho.output_option
  dirs : a.input.default_dirlist = u.input.default_dirlist
  mode : a.common.mode = u.common.mode
  gold : a.common.gold = u.common.gold

variable (roots : Roots) (error : PS σ → Bool → Bool → Str → ε) (pe linking : Bool)

/-- The GNU direct branch with explicit boundary for the intervening
driver code. The entire post-state is specified, including the gold
copy, both strip flags and the previously cleared cross-driver bit. -/
theorem domain (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
    {disk args} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ CommandWords.Text line.val args) :
    ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
      parse front ops loaded args line s w = ok (.continued (trace loaded) (resumed t)) ∧
      CommandEnd.Ready (resumed t) (parts t) ∧
      ∀ a, AtCall (resumed t) a →
        finishOptions roots error a pe linking = ok (.Ok (),written a) ∧
        (written a).optimization.args.gold = false ∧ view (written a) = view a ∧
        (view a = view (resumed t) → a.elf_layout.build_id = t.elf_layout.build_id →
          CommandEnd.Ready (written a) (parts t)) := by
  obtain ⟨n,t,ran,full,x,l,o,d,m,g⟩ := read h first texts
  obtain ⟨u,run,_,k,v,also,_,eq,_⟩ := DriverParsedState.domain front ops loaded h first texts
  rw [ran,ok.injEq] at also
  cases also
  subst u
  have r := resumedReady (ready h first texts ran)
  refine ⟨n,t,ran,full,run,r,?_⟩
  intro a p
  have ordinary : Ordinary a :=
    ⟨(congrArg (·.val) p.roots).trans x,p.ld64.trans l,p.output.trans o,p.dirs.trans d⟩
  exact ⟨success roots error pe linking ordinary (p.mode.trans m),p.gold.trans g,rfl,
    fun same id => transfer r same id⟩

/-- Evaluate directly on the continuation. This specialization has no
intermediate preservation hypotheses. -/
theorem continued (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
    {disk args} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ CommandWords.Text line.val args) :
    ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
      parse front ops loaded args line s w = ok (.continued (trace loaded) (resumed t)) ∧
      finishOptions roots error (resumed t) pe linking = ok (.Ok (),written (resumed t)) ∧
      (written (resumed t)).optimization.args.gold = false ∧
      (written (resumed t)).common.cross_driver_options = false ∧
      CommandEnd.Ready (written (resumed t)) (parts t) := by
  obtain ⟨n,t,ran,full,parsed,_,call⟩ := domain roots error pe linking front ops loaded h first texts
  obtain ⟨done_,gold,_,r⟩ := call (resumed t) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨n,t,ran,full,parsed,done_,gold,rfl,r rfl rfl⟩

#print axioms transfer
#print axioms domain
#print axioms continued
end DriverOptionsFinish
