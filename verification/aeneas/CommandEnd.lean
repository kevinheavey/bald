import CommandFinish
import CommandSteps

/-! From the state that `CommandSettle` leaves to the options of the link, through all of `bald_args_finish::finish`. `CommandSteps.finish_view`
proves what `CommandFinish.Finished` assumes about the order of the steps, so for a command without a script nothing about them is assumed. -/
open Aeneas Aeneas.Std Result
open bald_args CommandOptions CommandAsked CommandHanded CommandSettle CommandSteps
open LinkReference.Command (State)
namespace CommandEnd
variable {σ : Type} [Foreign σ] {R : Type}

/-- The state after the requests of the words are settled: it has the options of `b`, and the numbers of `--defsym` are in one list. -/
structure Ready (s : bald_args_state.ParseState (σ := σ)) (b : Bald σ) : Prop where
  simple : Simple (view s)
  targets : s.script.script_targets.val = []
  kept : Kept b s.elf_layout.args s.elf_link.args s.elf_dynamic.args
  z : s.elf_link.z = b.link.z
  reports : s.elf_link.unresolved_diagnostics = b.link.unresolved_diagnostics
  undefined : s.elf_dynamic.args.undefined = b.dynamic.args.undefined
  values : s.elf_dynamic.args.defsyms.val = b.dynamic.args.defsyms.val ++ b.dynamic.exports.val.flatMap numbers'
  explicit : s.elf_dynamic.dynamic_list_explicit = lists b
  build : s.elf_layout.build_id = b.layout.build_id
  mode : s.common.mode = b.common.mode
  soname : s.common.args.soname = b.common.args.soname
  entry : s.common.args.entry = b.common.args.entry
  init : s.common.args.init = b.common.args.init
  paths : s.common.args.rpath = b.common.args.rpath
  base : s.common.args.image_base = b.common.args.image_base
  fatal : s.common.args.fatal_warnings = b.common.args.fatal_warnings
  hidden : s.common.args.no_warnings = b.common.args.no_warnings

theorem saw {m : bald_args_output_mode.State} (gnu : ∃ g, m = .Gnu g) {left}
    (h : (do let saw ← bald_args_output_mode.OutputMode.saw_shared m
             if saw then do
               let b ← bald_args_output_mode.OutputMode.shared m
               ok (!b)
             else ok false) = ok left) : left = (shared m && !isShared m) := by
  have own := (CommandFinish.modes gnu).2
  obtain ⟨g,rfl⟩ := gnu
  simp only [own] at h
  rcases g with b | b | _ | b <;> (try cases b) <;>
    simpa [bald_args_output_mode.OutputMode.saw_shared,bald_args_output_mode.Gnu.was_shared,shared,isShared,eq_comm] using h

theorem resolved {x : bald_args_build_id.Selection} {id} (h : bald_args_build_id.Selection.resolve x = ok (.Ok id)) :
    (id.bind fun id => identity (.Selected id)) = identity x := by
  cases x with
  | Random =>
    unfold bald_args_build_id.Selection.resolve at h
    dsimp only at h
    obtain ⟨⟨_,_⟩,_,h⟩ := CommandSteps.bound h
    obtain ⟨⟨_,_⟩,_,h⟩ := CommandSteps.bound h
    obtain ⟨_,_,h⟩ := CommandSteps.bound h
    obtain ⟨_,_,h⟩ := tried h (by
      intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    ends h
    rfl
  | Invalid => simp [bald_args_build_id.Selection.resolve] at h
  | _ => simp [bald_args_build_id.Selection.resolve] at h; subst h; rfl

/-- **What `Finished` asks for holds after `finish`.** -/
theorem finished {s t : bald_args_state.ParseState (σ := σ)} {b : Bald σ} {out} (r : Ready s b) (h : Ends s t out) :
    ∃ states kind left debug hash dirs elf errors lib o,
      CommandFinish.Finished b t.common t.elf_dynamic states out.common kind left b.dynamic.args.dynamic_data ∧
      states.elf_layout.args.section_ordering_script = none ∧
      bald_args_build_elf.build_elf_args states (kind,left) debug hash dirs t.input.link_static t.input.as_needed = ok (.Ok elf) ∧
      (elf.layout.section_ordering_script = none → out.elf = {elf with linking :=
        {elf.linking with lld_bracket_error := errors, lld_options := lib, out_implib := o}}) := by
  obtain ⟨same,id,address,replaced,macho,left,lib,d,kind,files,names,icf,threads,opt,elf,debug,hash,dirs,errors,o,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have v := Simple.of_past same r.simple
  have link : {t.elf_link.args with incremental := false, gc_report := .Disabled} =
      ({s.elf_link.args with incremental := false, gc_report := .Disabled} : bald_args_elf.LinkingArgs) := congrArg View.link same
  have dynamic : {t.elf_dynamic.args with version_script := none} = {s.elf_dynamic.args with version_script := none} := congrArg View.dynamic same
  have mode : t.common.mode = b.common.mode := (congrArg View.mode same).trans r.mode
  refine ⟨_,kind,left,debug,hash,dirs,elf,errors,lib,o,?_,congrArg View.fragment same |>.trans r.simple.fragment,h6,h7⟩
  exact {
    lld := rfl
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
    build := by rw [resolved h1,r.build]
    undefined := (congrArg (·.undefined) dynamic).trans r.undefined
    values := (congrArg (·.defsyms.val) dynamic).trans r.values
    explicit := (congrArg View.explicit same).trans r.explicit
    data := rfl
    enters := ⟨address,replaced,h2⟩
    makes := ⟨files,names,icf,threads,h5⟩
    mode := mode
    kind := ⟨macho,h3⟩
    left := saw v.gnu h4
    soname := (congrArg View.soname same).trans r.soname
    entry := (congrArg View.entry same).trans r.entry
    init := (congrArg View.init same).trans r.init
    paths := (congrArg View.paths same).trans r.paths
    base := (congrArg View.base same).trans r.base
    fatal := (congrArg View.fatal same).trans r.fatal
    hidden := (congrArg View.hidden same).trans r.hidden }

/-- **The options that a link gets from Bald's parser agree with those of the Lean linker**, for a command that `Carries` covers and that needs no
script. `I` stands for what `finish` gets from files and for its messages, and nothing is assumed about it. -/
theorem end_agrees {t : State} {b : Bald σ} (h : Carries t b) (paged : t.job.loading.magic = .demand) (whole : partly b.common.mode = false)
    {s : bald_args_state.ParseState (σ := σ)} (ready : Ready s b) {I : bald_args_finish.Rest (σ := σ) R}
    {g : bald_args_finish.Grammar} (gnu : g.gnu = true) (elf : g.elf = true) {r r' : R} {out}
    (run : bald_args_finish.finish I s g r = ok (.Ok out,r')) {own : SystemLink.Options} {f : LinkFinish.Options}
    (agrees : (asked b).Agrees own f) (start : own.needsEntry = false → own.entry = none) :
    ∃ now, told ⟨out.common,out.elf⟩ b.dynamic.args.dynamic_data = ok now ∧ now.Agrees own f := by
  obtain ⟨u,ends⟩ := finish_view ready.simple ready.targets gnu elf run
  obtain ⟨states,kind,left,debug,hash,dirs,made,errors,lib,o,done,fragment,built,last⟩ := finished ready ends
  obtain ⟨made',now,built',tells,agree⟩ := CommandFinish.finished_agrees h paged whole done agrees start debug hash dirs u.input.link_static u.input.as_needed
  obtain rfl : made = made' := by simpa using built.symm.trans built'
  obtain ⟨other,built',hands⟩ := handed (s := states) (by rw [done.z]; exact h.elf.2.2) kind left debug hash dirs u.input.link_static u.input.as_needed
  obtain rfl : made = other := by simpa using built.symm.trans built'
  rw [last (by rw [hands.layout]; exact fragment)]
  exact ⟨now,tells,agree⟩

#print axioms end_agrees
end CommandEnd
