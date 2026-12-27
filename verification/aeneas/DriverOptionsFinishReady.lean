import DriverOptionsFinishRead
import CommandEnd
import Batteries.Tactic.OpenPrivate

/-! Establish the input invariant of CommandEnd from the actual default
constructor and GNU word loop. The script state is outside the eight fields
in BaldStageCommand.parts and is tracked separately. -/
namespace DriverOptionsFinish
open Aeneas Aeneas.Std Result bald_args CommandOptions DriverParsedState
open BaldStageCommand (First parts)
open LinkReference.Equivalence.DriverGnuDomain (Domain)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {σ : Type} [Foreign σ] {s t : State σ} {w : bald_args_plain.words.Before (σ := σ)}
    {line : Slice Str} {n : Std.Usize}

private structure Plain (b : Bald σ) : Prop where
  thumb : b.common.args.thumb_entry = none
  power : b.common.generic_ppc = false
  metal : b.optimization.args.arm.bare_metal = false
  format : b.optimization.args.oformat = none
  fragment : b.layout.args.section_ordering_script = none
  exprs : b.dynamic.defsym_exprs.val = []
  ordered : b.dynamic.defsym_order.val = []
  aliases : b.dynamic.args.defsym_aliases.val = []
  exports : b.dynamic.exports.val = []
  explicit : b.dynamic.dynamic_list_explicit = false

/-- Inspect only the default operations that supply these fields. The
symbol-list constructor, for instance, need not be computed. -/
private theorem defaults (first : First s w) : Plain (parts s) := by
  have d := first.parts
  have common := d.common
  change bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok s.common at common
  unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at common
  obtain ⟨_,_,common⟩ := CommandSteps.bound common
  obtain ⟨_,args,common⟩ := CommandSteps.bound common
  iterate 5 obtain ⟨_,_,common⟩ := CommandSteps.bound common
  unfold bald_args_common.CommonArgs.Insts.CoreDefaultDefault.default at args
  iterate 4 obtain ⟨_,_,args⟩ := CommandSteps.bound args
  obtain ⟨_,entry,args⟩ := CommandSteps.bound args
  iterate 8 obtain ⟨_,_,args⟩ := CommandSteps.bound args
  have thumb : s.common.args.thumb_entry = none ∧ s.common.generic_ppc = false := by
    rw [← CommandSteps.of_ok common,← CommandSteps.of_ok args]
    exact ⟨(CommandSteps.of_ok entry).symm,rfl⟩
  have layout := d.layout
  change bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default = ok s.elf_layout at layout
  unfold bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default at layout
  obtain ⟨_,_,layout⟩ := CommandSteps.bound layout
  obtain ⟨_,la,layout⟩ := CommandSteps.bound layout
  iterate 2 obtain ⟨_,_,layout⟩ := CommandSteps.bound layout
  unfold bald_args_elf.LayoutArgs.Insts.CoreDefaultDefault.default at la
  iterate 8 obtain ⟨_,_,la⟩ := CommandSteps.bound la
  obtain ⟨_,empty,la⟩ := CommandSteps.bound la
  iterate 9 obtain ⟨_,_,la⟩ := CommandSteps.bound la
  have fragment : s.elf_layout.args.section_ordering_script = none := by
    rw [← CommandSteps.of_ok layout,← CommandSteps.of_ok la]
    exact (CommandSteps.of_ok empty).symm
  have opt := d.optimization
  change bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default = ok s.optimization at opt
  simp only [bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default,
    bald_args_elf.OptimizationArgs.Insts.CoreDefaultDefault.default,
    bald_args_elf.ArmOptions.Insts.CoreDefaultDefault.default,
    bald_args_elf_formats.Memtag.Insts.CoreDefaultDefault.default,bald_args_elf.FixV4bx.Insts.CoreDefaultDefault.default,
    bald_aarch64_errata_types.Vfp11Fix.Insts.CoreDefaultDefault.default,
    bald_aarch64_errata_types.Stm32l4xxFix.Insts.CoreDefaultDefault.default,
    bald_balanced_order_types.Compression.Insts.CoreDefaultDefault.default,
    bald_balanced_order_types.BalancedOrder.Insts.CoreDefaultDefault.default,
    bald_call_graph_types.CallGraphProfileSort.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bind_ok,ok.injEq] at opt
  have dyn := d.dynamic
  change bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default = ok s.elf_dynamic at dyn
  simp only [bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default,
    bald_args_elf.DynamicArgs.Insts.CoreDefaultDefault.default,
    bald_args_elf.Bsymbolic.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bind_ok,ok.injEq] at dyn
  unfold parts
  rw [← opt,← dyn]
  exact ⟨thumb.1,thumb.2,rfl,rfl,fragment,rfl,rfl,rfl,rfl,rfl⟩

private theorem scripts (first : First s w) (ran : bald_args_plain.words.start s w line = ok (n,t)) :
    t.script.script_sections = none ∧ t.script.script_targets.val = [] ∧
    t.script.script_entry = none ∧ t.script.startup_file = none ∧
    t.script.format_events.val = [] ∧ t.script.search_dirs.2 = false := by
  have script : bald_args_state.ScriptState.Insts.CoreDefaultDefault.default = ok s.script := by
    have h := first.fresh
    unfold bald_args_state.ParseState.Insts.CoreDefaultDefault.default at h
    iterate 8 obtain ⟨_,_,h⟩ := CommandSteps.bound h
    obtain ⟨_,sc,h⟩ := CommandSteps.bound h
    iterate 7 obtain ⟨_,_,h⟩ := CommandSteps.bound h
    cases CommandSteps.of_ok h
    exact sc
  obtain ⟨incremental,root,native,_,lld,gnu⟩ := first.quiet
  simp only [bald_args_plain.words.start,bald_args_state.ParseState.set_lld,
    bald_args_output_mode.OutputMode.new,bald_args_brackets.InputGroups.new,core.bool.Bool.then_some,
    bald_args_brackets.scan.Ordinal.Insts.CoreDefaultDefault.default,
    bald_args_brackets.LldBrackets.Insts.CoreDefaultDefault.default,
    bald_args_brackets.Position.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,incremental,root,lld,gnu,bind_ok,↓reduceIte,Bool.false_eq_true,
    bald_args_plain.words.front,bald_native_argv.Parse.impl.active,native] at ran
  obtain ⟨⟨_,_,_,_,_,_,_,_,_⟩,_,eq⟩ := CommandSteps.bound ran
  cases CommandSteps.of_ok eq
  simp only [bald_args_state.ScriptState.Insts.CoreDefaultDefault.default,
    bald_script_text.replay.InsertScripts.Insts.CoreDefaultDefault.default,Pair.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at script
  rw [← script]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- On the direct GNU domain there is no remaining script, nonnumeric
assignment or foreign target option to discharge before finish. -/
theorem ready {disk args} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ CommandWords.Text line.val args)
    (ran : bald_args_plain.words.start s w line = ok (n,t)) :
    CommandEnd.Ready t (parts t) := by
  obtain ⟨strip,i,eq⟩ := partsAt h first texts ran
  have old := defaults first
  have mode : (parts t).common.mode = .Gnu (.Executable false) := by rw [eq]; cases strip <;> rfl
  have d : Plain (parts t) := by
    rw [eq]
    cases strip <;> exact ⟨old.thumb,old.power,old.metal,old.format,old.fragment,old.exprs,old.ordered,
      old.aliases,old.exports,old.explicit⟩
  obtain ⟨sections,targets,called,startup,events,dirs⟩ := scripts first ran
  refine ⟨⟨⟨_,mode⟩,d.thumb,d.power,d.metal,d.fragment,d.exprs,d.ordered,d.aliases,d.format,
    sections,dirs,called,startup,events⟩,targets,?_,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · constructor <;> rfl
  · rw [d.exports]; simp
  · rw [CommandAsked.lists,d.exports]; exact d.explicit

/-- The cross-driver flag written at Continue is absent from the finish view. -/
theorem resumedReady (h : CommandEnd.Ready t (parts t)) :
    CommandEnd.Ready (resumed t) (parts t) :=
  ⟨h.simple,h.targets,h.kept,h.z,h.reports,h.undefined,h.values,h.explicit,h.build,h.mode,h.soname,
    h.entry,h.init,h.paths,h.base,h.fatal,h.hidden⟩

#print axioms ready
#print axioms resumedReady
end DriverOptionsFinish
