import DriverProductionCommand
import CommandSteps
import DriverProductionCommandSelector

/-! The script state is outside the eight fields compared by Carries.
Inspect the whole value returned by words::start. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain BaldStageCommand CommandWords
variable {σ : Type} [Foreign σ]

theorem scriptDefault {s : bald_args_state.ParseState (σ := σ)} {w} (first : First s w) :
    bald_args_state.ScriptState.Insts.CoreDefaultDefault.default = ok s.script := by
  have e := first.fresh
  unfold bald_args_state.ParseState.Insts.CoreDefaultDefault.default at e
  iterate 8 obtain ⟨_,_,e⟩ := CommandSteps.bound e
  obtain ⟨_,script,e⟩ := CommandSteps.bound e
  iterate 7 obtain ⟨_,_,e⟩ := CommandSteps.bound e
  cases CommandSteps.of_ok e
  exact script

theorem noScript {s t : bald_args_state.ParseState (σ := σ)} {w} (first : First s w)
    {line n} (run : bald_args_plain.words.start s w line = ok (n,t)) :
    t.script.explicit_script = false ∧ t.script.default_script = none ∧
    t.script.script_sections = none ∧ t.script.script_targets.val = [] ∧
    t.script.script_entry = none ∧ t.script.startup_file = none ∧
    t.script.format_events.val = [] ∧ t.script.search_dirs.2 = false := by
  have script := scriptDefault first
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
  simp only [bald_args_state.ScriptState.Insts.CoreDefaultDefault.default,
    bald_script_text.replay.InsertScripts.Insts.CoreDefaultDefault.default,Pair.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at script
  rw [← script]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Full translated consumption and the actual output fields, including
the script state which is not represented in BaldStage.Settings. -/
theorem started {disk strip paths} (h : Domain disk (argv strip paths))
    {line : Slice Str} (texts : List.Forall₂ Text line.val (argv strip paths))
    {s : bald_args_state.ParseState (σ := σ)} {w} (first : First s w) :
    ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
      t.script.explicit_script = false ∧ t.script.default_script = none ∧
      t.script.script_sections = none ∧ t.script.script_targets.val = [] ∧
      t.elf_link.z.multiple_definitions = .Reject ∧ t.common.args.no_warnings = false ∧
      t.elf_layout.static_mode = true ∧ t.elf_layout.args.gc_sections = false ∧
      Policy (CommandAsked.asked (parts t)) ∧
      settings (parts t) (argv strip paths) = projected strip paths := by
  obtain ⟨_,⟨n,t,run,all,rfl⟩,c⟩ := consume h texts first
  obtain ⟨a,b,d,e,_⟩ := noScript first run
  exact ⟨n,t,run,all,a,b,d,e,c.more.multiple,c.more.quiet.symm,c.more.leading,c.gc,policy c,projection c⟩

/-- Join the two catalogs at the booleans copied by parse_options.
Assume the scan chose GNU with no PE emulation, no external settings,
and the full UTF-8 argv passed the two front-slice filters. -/
def invoke (s : bald_args_state.ParseState (σ := σ)) (line : Slice Str) :
    Result (Usize × bald_args_state.ParseState (σ := σ)) := do
  let (lld,gnu) ← flags .Gnu .Other true false
  bald_args_plain.words.start s
    ⟨none,none,none,⟨false,alloc.vec.Vec.new _,0#usize⟩,alloc.vec.Vec.new _,lld,gnu⟩ line

theorem invocation {disk strip paths} (h : Domain disk (argv strip paths))
    {s : bald_args_state.ParseState (σ := σ)}
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s) :
    inv.select (argv strip paths) = .ok (⟨.bfd,false⟩,argv strip paths) ∧
    ∃ line : Slice Str, List.Forall₂ Text line.val (argv strip paths) ∧
      ∃ n t, invoke s line = ok (n,t) ∧ n.val = line.val.length ∧
        t.script.explicit_script = false ∧ t.script.default_script = none ∧
        t.script.script_sections = none ∧ t.script.script_targets.val = [] ∧
        t.elf_link.z.multiple_definitions = .Reject ∧ t.common.args.no_warnings = false ∧
        t.elf_layout.static_mode = true ∧ t.elf_layout.args.gc_sections = false ∧
        Policy (CommandAsked.asked (parts t)) ∧
        settings (parts t) (argv strip paths) = projected strip paths := by
  obtain ⟨profile_,mode⟩ := selected h
  obtain ⟨many,size⟩ := room h
  obtain ⟨line,texts⟩ := CommandClaim.command_texts (by scalar_tac) (CommandClaim.each_small size)
  refine ⟨profile_,line,texts,?_⟩
  simp only [invoke,mode,Aeneas.Std.bind_ok]
  exact started (w := ⟨none,none,none,⟨false,alloc.vec.Vec.new _,0#usize⟩,alloc.vec.Vec.new _,false,true⟩) h texts ⟨fresh,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

#print axioms invocation
#print axioms started
#print axioms scriptDefault
#print axioms noScript
end LinkReference.Equivalence.DriverProductionCommand
