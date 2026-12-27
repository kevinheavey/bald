import DriverPostDefaultsRead
import CommandCases

/-! Fields handed to LinkArgs by the actual finish::build. The result
lemma allows arbitrary Rest calls. The existence lemma uses the command
catalog's quiet interpretation. -/
namespace DriverPostDefaults
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandSteps
open DriverParsedState (State)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

section
variable {σ : Type} [Foreign σ] {s : State σ}

structure Off (a : bald_args_elf.LinkArgs (σ := σ)) : Prop where
  define_ : a.elf.linking.no_define_common = false
  names : a.elf.diagnostics.why_live.val = []
  counts : a.elf.diagnostics.print_symbol_counts = none
  icf : a.common.icf = .None
  gc : a.elf.layout.gc_sections = false
  kind : a.elf.output_kind = .Executable
  lld : a.elf.linking.ld_lld = false
  version : a.elf.dynamic.version_exports_section = none
  script : a.elf.script.script_sections = none

private theorem elfFields {b : bald_args_build_elf.ElfBuildStates (σ := σ)}
    {debug hash dirs static needed elf}
    (run : bald_args_build_elf.build_elf_args b (.Executable,false) debug hash dirs static needed =
      ok (.Ok elf)) (sections : b.script.script_sections = none) :
    elf.linking.no_define_common = b.elf_link.args.no_define_common ∧
    elf.diagnostics.why_live = b.diagnostics.args.why_live ∧
    elf.diagnostics.print_symbol_counts = b.diagnostics.args.print_symbol_counts ∧
    elf.layout.gc_sections = b.elf_layout.args.gc_sections ∧
    elf.output_kind = .Executable ∧ elf.linking.ld_lld = b.elf_link.args.ld_lld ∧
    elf.dynamic.version_exports_section = b.elf_dynamic.args.version_exports_section ∧
    elf.script.script_sections = none ∧
    elf.layout.section_ordering_script = b.elf_layout.args.section_ordering_script := by
  unfold bald_args_build_elf.build_elf_args at run
  dsimp only at run
  iterate 5 obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  iterate 3 obtain ⟨_,_,run⟩ := bound run
  went run
  iterate 14 obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,mapped,run⟩ := bound run
  rw [sections] at mapped
  obtain rfl := of_ok mapped
  obtain ⟨_,_,run⟩ := bound run
  ends run
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem commonIcf {files names threads a}
    (run : bald_args_plain.finish.common_args s.common.args s.common.mode s.elf_link.z
      files names .None threads = ok a) : a.icf = .None := by
  unfold bald_args_plain.finish.common_args at run
  iterate 4 obtain ⟨_,_,run⟩ := bound run
  ends run
  rfl

private theorem completed {R : Type} {I : Rest (σ := σ) R} {e p r f u}
    (run : complete I e p r = ok (.Ok (),f,u)) (frag : e.layout.section_ordering_script = none) :
    ∃ o, f = {e with linking := {e.linking with out_implib := o}} :=
  complete_run frag run

theorem built (h : Plain s) (frag : s.elf_layout.args.section_ordering_script = none)
    {R : Type} {I : Rest (σ := σ) R} {g r id derived out r'}
    (run : build I s g r (.Executable,false) id derived = ok (.Ok out,r')) :
    Off ⟨out.common,out.elf⟩ := by
  unfold build at run
  dsimp only at run
  iterate 2 (replace run := bound run; obtain ⟨_,_,run⟩ := run)
  replace run := bound run; obtain ⟨_,icf,run⟩ := run
  rw [h.icf] at icf
  obtain rfl := of_ok icf
  iterate 2 (replace run := bound run; obtain ⟨_,_,run⟩ := run)
  replace run := bound run; obtain ⟨_,common,run⟩ := run
  replace run := bound run; obtain ⟨q,made,run⟩ := run
  replace run := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨_,rfl,run⟩ := run
  dsimp only at run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨q,_,_⟩,last,run⟩ := run
  replace run := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨_,rfl,run⟩ := run
  dsimp only at run
  ends run
  obtain ⟨nd,names,counts,gc,k,lld,v,sc,f⟩ := elfFields made h.script
  obtain ⟨_,rfl⟩ := completed last (f.trans frag)
  exact ⟨nd.trans h.noDefine, (congrArg (·.val) names).trans h.symbols,
    counts.trans h.counts,commonIcf (s := s) common,gc.trans h.gc,k,lld.trans h.lld,v.trans h.version,sc⟩

def gnu : Grammar := ⟨true,true,false⟩

private theorem commonExists (s : State σ) (mode : s.common.mode = .Gnu (.Executable false))
    (names threads) : ∃ c, bald_args_plain.finish.common_args s.common.args s.common.mode
      s.elf_link.z (s.input.inputs,s.input.lib_dirs) names .None threads = ok c := by
  have m := CommandFinish.allowed s.elf_link.z.multiple_definitions
  unfold bald_args_plain.finish.common_args
  rw [mode]
  split <;> simp only [bind_ok,m,bald_args_output_mode.OutputMode.shared,
    bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.requests,
    bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,
    bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_pie] <;> exact ⟨_,rfl⟩

private theorem brackets (x : bald_args_brackets.InputGroups) :
    ∃ o, bald_args_brackets.InputGroups.lld_error x = ok o := by
  unfold bald_args_brackets.InputGroups.lld_error bald_args_brackets.LldBrackets.error
  rcases x.lld.first_error with _ | (_|_|_|_|_) <;>
    simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleErrorSharedStaticStr.call_once,bald_args_brackets.Error.message]

end

local instance : bald_args.Foreign Unit := CommandDriver.world

theorem existsBuild {u : State Unit} (h : Plain u)
    (frag : u.elf_layout.args.section_ordering_script = none)
    (valid : ∀ m, u.elf_link.z.packing_format ≠ .Invalid m) (id derived) :
    ∃ out, build CommandCases.quiet u gnu () (.Executable,false) id derived = ok (.Ok out,()) := by
  let b : bald_args_build_elf.ElfBuildStates (σ := Unit) :=
    ⟨id,false,u.elf_layout,u.elf_link,u.elf_dynamic,u.diagnostics,u.script,u.optimization⟩
  have work : ∃ n, bald_args_threads.Threads.workers u.common.threads = ok n := by
    cases u.common.threads <;> exact ⟨_,rfl⟩
  obtain ⟨n,workers⟩ := work
  obtain ⟨c,common⟩ := commonExists u h.mode (u.common.args.output,derived.time_trace) n
  obtain ⟨o,err⟩ := brackets u.input.groups
  have dirs : ∃ d, (if u.common.information.no_standard_libraries then ok false
      else if false then ok false else ok (decide (¬gnu.pe = true)) : Result Bool) = ok d := by
    split <;> exact ⟨_,rfl⟩
  obtain ⟨d,dir⟩ := dirs
  obtain ⟨e,run,_⟩ := CommandHanded.handed (s := b) valid .Executable false derived.debug_file
    u.common.aux_hash (d,u.common.information.no_standard_libraries) u.input.link_static u.input.as_needed
  have f : e.layout.section_ordering_script = none :=
    (elfFields run h.script).2.2.2.2.2.2.2.2.trans frag
  have lld : bald_args_output_mode.OutputMode.lld u.common.mode = ok false := by rw [h.mode]; rfl
  unfold build
  unfold b at run
  simp only [lld,bind_ok]
  rw [dir]
  simp only [bind_ok,h.icf,bald_args_state.IcfRequest.mode,workers,
    std.path.PathBuf.Insts.CoreCloneClone.clone,common,run,core.result.Result.Insts.CoreOpsTry.branch,
    err,complete,f,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
  simp [CommandCases.quiet]
  repeat' split
  all_goals simp [bind_ok]

#print axioms built
#print axioms existsBuild
end DriverPostDefaults
