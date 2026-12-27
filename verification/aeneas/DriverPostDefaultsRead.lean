import DriverFrontJoined
import DriverPostOptions

/-! Keep the fields discarded by the command comparison, including the
diagnostics record outside BaldStageCommand.parts. -/
namespace DriverPostDefaults
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Command LinkReference.Equivalence DriverProductionCommand
open CommandWords CommandOptions CommandInputs CommandTaken
open BaldStageCommand (First ready parts)
open DriverParsedState (State argv)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {σ : Type} [Foreign σ] {s t : State σ}
  {w : bald_args_plain.words.Before (σ := σ)} {line : Slice Str} {n : Usize}

private theorem reports (first : First s w)
    (run : bald_args_plain.words.start s w line = ok (n,t)) :
    t.diagnostics.args.why_live.val = [] ∧ t.diagnostics.args.print_symbol_counts = none := by
  have e := first.fresh
  unfold bald_args_state.ParseState.Insts.CoreDefaultDefault.default at e
  iterate 6 obtain ⟨_,_,e⟩ := CommandSteps.bound e
  obtain ⟨_,diag,e⟩ := CommandSteps.bound e
  iterate 9 obtain ⟨_,_,e⟩ := CommandSteps.bound e
  cases CommandSteps.of_ok e
  obtain ⟨incremental,root,native,_,lld,gnu⟩ := first.quiet
  simp only [bald_args_plain.words.start,bald_args_state.ParseState.set_lld,
    bald_args_output_mode.OutputMode.new,bald_args_brackets.InputGroups.new,core.bool.Bool.then_some,
    bald_args_brackets.scan.Ordinal.Insts.CoreDefaultDefault.default,
    bald_args_brackets.LldBrackets.Insts.CoreDefaultDefault.default,
    bald_args_brackets.Position.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,incremental,root,lld,gnu,bind_ok,↓reduceIte,Bool.false_eq_true,
    bald_args_plain.words.front,bald_native_argv.Parse.impl.active,native] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_⟩,_,e⟩ := CommandSteps.bound run
  cases CommandSteps.of_ok e
  simp only [bald_args_state.DiagnosticsState.Insts.CoreDefaultDefault.default,
    bald_args_elf.DiagnosticsArgs.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default,
    bald_args_common.side_output.Destination.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at diag
  cases diag
  exact ⟨rfl,rfl⟩

private def fields (b : Bald σ) :=
  (b.link.args.no_define_common, b.link.args.ld_lld, b.common.icf, b.dynamic.args.version_exports_section,
    b.common.mode)

private theorem initial (first : First s w) : fields (ready s w) =
    (false,false,.Mode .None,none,.Gnu (.Executable false)) := by
  have l := first.parts.link
  have c := first.parts.common
  have d := first.parts.dynamic
  unfold bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default at l
  obtain ⟨_,a,l⟩ := CommandSteps.bound l
  iterate 3 obtain ⟨_,_,l⟩ := CommandSteps.bound l
  unfold bald_args_elf.LinkingArgs.Insts.CoreDefaultDefault.default at a
  simp only [core.default.DefaultBool.default, bind_ok] at a
  repeat obtain ⟨_,_,a⟩ := CommandSteps.bound a
  unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at c
  iterate 7 obtain ⟨_,_,c⟩ := CommandSteps.bound c
  unfold bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default at d
  obtain ⟨_,da,d⟩ := CommandSteps.bound d
  iterate 7 obtain ⟨_,_,d⟩ := CommandSteps.bound d
  unfold bald_args_elf.DynamicArgs.Insts.CoreDefaultDefault.default at da
  simp only [core.option.Option.Insts.CoreDefaultDefault.default, bind_ok] at da
  repeat obtain ⟨_,_,da⟩ := CommandSteps.bound da
  have link := CommandSteps.of_ok l
  have common := CommandSteps.of_ok c
  have dyn := CommandSteps.of_ok d
  rw [← CommandSteps.of_ok a] at link
  rw [← CommandSteps.of_ok da] at dyn
  simp only at link common dyn
  simp only [fields,← link,← common,← dyn]

structure Plain (u : State σ) : Prop where
  noDefine : u.elf_link.args.no_define_common = false
  lld : u.elf_link.args.ld_lld = false
  icf : u.common.icf = .Mode .None
  version : u.elf_dynamic.args.version_exports_section = none
  mode : u.common.mode = .Gnu (.Executable false)
  symbols : u.diagnostics.args.why_live.val = []
  counts : u.diagnostics.args.print_symbol_counts = none
  gc : u.elf_layout.args.gc_sections = false
  script : u.script.script_sections = none

theorem fromRead {disk strip paths} (h : DriverGnuDomain.Domain disk (argv strip paths))
    (first : First s w) (texts : List.Forall₂ Text line.val (argv strip paths))
    (run : bald_args_plain.words.start s w line = ok (n,t)) :
    Plain (DriverOptionsFinish.written (DriverParsedState.resumed t)) := by
  obtain ⟨choice,i,eq⟩ := DriverOptionsFinish.partsAt h first texts run
  have kept : fields (parts t) = fields (ready s w) := by
    rw [eq]; cases choice <;> rfl
  have f := kept.trans (initial first)
  simp only [fields,Prod.mk.injEq] at f
  obtain ⟨why,counts⟩ := reports first run
  obtain ⟨_,⟨_,_,ran,_,rfl⟩,carry⟩ := consume h texts first
  rw [run,ok.injEq] at ran
  cases ran
  obtain ⟨_,_,sections,_⟩ := noScript first run
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2,why,counts,carry.gc,sections⟩

#print axioms fromRead
end DriverPostDefaults
