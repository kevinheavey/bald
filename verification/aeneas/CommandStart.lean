import CommandLine
import Straight

/-! The state from which Bald's parser starts. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions CommandLine CommandRead
namespace CommandStart
variable {σ : Type} [Foreign σ]

theorem input : ∃ i, bald_args_state.InputState.Insts.CoreDefaultDefault.default = ok i ∧
    i.native_argv.active = false ∧ i.as_needed = false ∧ i.copy_needed = false ∧ i.whole_archive = false ∧
    i.link_static = false ∧ i.binary_format = false ∧ i.inputs.val = [] ∧ i.lib_dirs.val = [] ∧
    i.groups = ⟨.Gnu 0#u32,0#u32,⟨.Outside,none,false,none⟩,none⟩ := by
  simp [bald_args_state.InputState.Insts.CoreDefaultDefault.default,
    bald_native_argv.Parse.Insts.CoreDefaultDefault.default,
    bald_args_brackets.InputGroups.Insts.CoreDefaultDefault.default,bald_args_brackets.InputGroups.new,
    bald_args_brackets.scan.Ordinal.Insts.CoreDefaultDefault.default,
    bald_args_brackets.LldBrackets.Insts.CoreDefaultDefault.default,
    bald_args_brackets.Position.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  constructor

theorem common : ∃ c, bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok c ∧
    c.mode = .Gnu (.Executable false) ∧ c.args.output = (toStr "a.out").val ∧ c.args.entry = .DriverDefault ∧
    c.args.strip_all = false ∧ c.args.strip_debug = false ∧ c.args.discard_locals = false ∧
    c.args.temporaries = .OutsideMerge := by
  simp [bald_args_state.CommonState.Insts.CoreDefaultDefault.default,std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
    bald_args_common.CommonArgs.Insts.CoreDefaultDefault.default,
    bald_args_threads.Threads.Insts.CoreDefaultDefault.default,
    bald_args_output_mode.OutputMode.Insts.CoreDefaultDefault.default,
    bald_args_state.ordering.Orders.Insts.CoreDefaultDefault.default,
    bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default,
    bald_args_gnu_defaults.Information.Insts.CoreDefaultDefault.default,Str.Insts.CoreConvertAsRefOsStr.as_ref,
    std.path.PathBuf.Insts.CoreDefaultDefault.default,bald_args_common.EntryPoint.Insts.CoreDefaultDefault.default,
    bald_args_common.Temporaries.Insts.CoreDefaultDefault.default,
    bald_args_common.IcfArg.Insts.CoreDefaultDefault.default,
    bald_args_threads.Selection.Insts.CoreDefaultDefault.default,bald_args_output_mode.OutputMode.new,
    bald_args_state.ordering.Requests.Insts.CoreDefaultDefault.default,
    bald_args_common.side_output.Destination.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default]

theorem layout {l : bald_symbol_list.SymbolList}
    (names : bald_symbol_list.SymbolList.Insts.CoreDefaultDefault.default = ok l) :
    ∃ x, bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default = ok x ∧
    x.args.gc_sections = false ∧ x.args.eh_frame_hdr = false ∧ x.static_mode = false ∧
    x.eh_frame_hdr_explicit = false ∧ x.build_id = .Disabled ∧ x.args.dynamic_linker_given = false := by
  have text : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "/lib64/ld-linux-x86-64.so.2") =
      ok "/lib64/ld-linux-x86-64.so.2" := by
    rw [toStr_str]
    exact text_str (by rw [U32.max_eq]; decide +kernel)
  simp [names,text,core.default.DefaultArray.default,
    bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default,
    bald_args_elf.LayoutArgs.Insts.CoreDefaultDefault.default,
    bald_args_build_id.Selection.Insts.CoreDefaultDefault.default,
    alloc.string.String.Insts.CoreDefaultDefault.default,bald_args_elf.SectionOrder.Insts.CoreDefaultDefault.default,
    bald_args_elf.Magic.Insts.CoreDefaultDefault.default,bald_args_elf.HashStyle.Insts.CoreDefaultDefault.default,
    bald_args_elf.DebugCompress.Insts.CoreDefaultDefault.default,
    bald_layout_control.LayoutControl.Insts.CoreDefaultDefault.default,
    bald_args_elf.ContentOptions.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]

theorem link : ∃ x, bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default = ok x ∧
    x.z.packing_format = .None ∧ x.args.incremental = false ∧
    x.z.now = false ∧ x.z.relro = true ∧ x.z.flags.no_copy_reloc = false ∧ x.z.execstack = none ∧
    x.args.plugins.val = [] ∧ x.args.plugin_opts.val = [] := by
  simp [bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default,
    bald_args_elf.LinkingArgs.Insts.CoreDefaultDefault.default,
    bald_args_unresolved.DiagnosticPolicy.Insts.CoreDefaultDefault.default,
    bald_args_state.ZOptions.Insts.CoreDefaultDefault.default,
    bald_args_elf.UndefAction.Insts.CoreDefaultDefault.default,
    bald_args_elf.OrphanHandling.Insts.CoreDefaultDefault.default,
    bald_args_common.GcReport.Insts.CoreDefaultDefault.default,bald_args_elf.ZFlags.Insts.CoreDefaultDefault.default,
    bald_args_elf.Unresolved.Insts.CoreDefaultDefault.default,
    bald_args_elf.SortCommon.Insts.CoreDefaultDefault.default,
    bald_args_unresolved.Severity.Insts.CoreDefaultDefault.default,
    bald_args_elf_formats.relocation_packing.PackingFormat.Insts.CoreDefaultDefault.default,
    bald_args_unresolved.UnresolvedPolicy.Insts.CoreDefaultDefault.default,
    bald_args_common.MultipleDefinitions.Insts.CoreDefaultDefault.default,
    bald_args_elf.CetOptions.Insts.CoreDefaultDefault.default,
    bald_args_elf.SymbolPolicy.Insts.CoreDefaultDefault.default,
    bald_args_elf.CallNop.Insts.CoreDefaultDefault.default,
    bald_args_unresolved.ObjectPolicy.Insts.CoreDefaultDefault.default,
    bald_args_unresolved.Preference.Insts.CoreDefaultDefault.default,
    bald_args_elf.CetReport.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default]

theorem dynamic : ∃ x, bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default = ok x ∧
    x.args.undefined.val = [] := by
  simp [bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default,
    bald_args_elf.DynamicArgs.Insts.CoreDefaultDefault.default,
    bald_args_elf.Bsymbolic.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default]

theorem macho : ∃ x, bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default = ok x ∧
    x.ld64_syntax = false ∧ x.output_option = none := by
  obtain ⟨p,p0⟩ : ∃ p, bald_args_macho.PlatformOptions.Insts.CoreDefaultDefault.default = ok p := by
    unfold bald_args_macho.PlatformOptions.Insts.CoreDefaultDefault.default
    -- The shifts wrap in a build without overflow checks.
    obtain ⟨v,both⟩ : ∃ v, (11#u32 <<< 16#i32 : Result Std.U32) = ok v ∧
        lift (Std.U32.wrapping_shl 11#u32 (IScalar.hcast .U32 16#i32)) = ok v :=
      ⟨_,Straight.shl 11#u32 16#i32 (by decide),congrArg ok (Straight.shlU32 11#u32 16#i32 (by decide))⟩
    simp only [both,bind_ok]
    exact ⟨_,rfl⟩
  unfold bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default
  rw [p0]
  simp [core.default.DefaultBool.default,
    bald_args_macho.option_policy.BalancedOrder.Insts.CoreDefaultDefault.default,
    bald_args_macho.option_policy.NegatableRefusals.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default,bald_args_macho.UndefinedTreatment.Insts.CoreDefaultDefault.default,
    bald_args_macho.Commons.Insts.CoreDefaultDefault.default,bald_par.Mutex.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default]

#print axioms input
#print axioms common
#print axioms layout
#print axioms link
#print axioms dynamic
#print axioms macho
end CommandStart
