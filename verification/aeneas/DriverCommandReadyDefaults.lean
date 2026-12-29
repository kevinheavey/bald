import DriverCommandReadyWords
import DriverCommandReadyFrontMir
import DriverOptionsFinish

/-! Use the two independent production MIR projections. In each profile
emit parse-a, plain, native, state, macho and common with proof_mir.py
(bald-args-<name>). With verification on PYTHONPATH, mirs keyed by these
names and checked the profile boolean, generate the imports with

    import driver_parsed_state_front as front, driver_options_finish as finish
    args = mirs["parse-a"], mirs["plain"], checked
    front.controls(*args)
    code = front.extract(*args).replace("DriverParsedState", "DriverCommandReadyFront")
    (work / "DriverCommandReadyFrontMir.lean").write_text("import Args\n" + code)
    finish.controls(mirs)
    (work / "DriverOptionsFinishMir.lean").write_text(finish.generate(mirs))

The separate namespace allows the settlement fragment to coexist with
the full parse_options translation. No parser control flow is generated here. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open DriverCommandReadyFront
open DriverOptionsFinish (PS)
open BaldStageCommand (First)
open CommandSteps (bound of_ok)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ : Type} [Foreign σ] {s : PS σ} {w : bald_args_plain.words.Before (σ := σ)}

structure Defaults (s : PS σ) : Prop where
  requests : ∃ names, s.elf_link.reports = reports names
  hidden : s.common.args.no_warnings = false
  fatal : s.common.args.fatal_warnings = false
  starts : s.elf_layout.args.control.short_segment_starts.val = [none,none,none]
  thumb : s.common.args.thumb_entry = none
  power : s.common.generic_ppc = false
  metal : s.optimization.args.arm.bare_metal = false
  format : s.optimization.args.oformat = none
  fragment : s.elf_layout.args.section_ordering_script = none
  exprs : s.elf_dynamic.defsym_exprs.val = []
  ordered : s.elf_dynamic.defsym_order.val = []
  aliases : s.elf_dynamic.args.defsym_aliases.val = []
  exports : s.elf_dynamic.exports = alloc.vec.Vec.new _
  explicit : s.elf_dynamic.dynamic_list_explicit = false
  roots : s.macho.syslibroot.val = []
  dirs : s.input.default_dirlist = none
  build : s.elf_layout.build_id = .Disabled

theorem defaults (first : First s w) : Defaults s := by
  have d := first.parts
  obtain ⟨_,names⟩ := d.names
  obtain ⟨layout,lo,_,_,_,_,id,_,_,_,_,_,_,_,starts,_⟩ := CommandStart.layout names
  have layoutEq : s.elf_layout = layout := of_ok (d.layout.symm.trans lo)
  obtain ⟨c,c0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nw,ft,_⟩ := CommandStart.common
  have commonEq : s.common = c := of_ok (d.common.symm.trans c0)
  have init : First s (DriverAfterOptions.before σ) := ⟨first.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have dirs : s.input.default_dirlist = none := (DriverAfterOptions.initial init).dirs
  have common := d.common
  change bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok s.common at common
  unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at common
  obtain ⟨_,_,common⟩ := bound common
  obtain ⟨_,args,common⟩ := bound common
  iterate 5 obtain ⟨_,_,common⟩ := bound common
  unfold bald_args_common.CommonArgs.Insts.CoreDefaultDefault.default at args
  iterate 4 obtain ⟨_,_,args⟩ := bound args
  obtain ⟨_,entry,args⟩ := bound args
  iterate 8 obtain ⟨_,_,args⟩ := bound args
  have thumb : s.common.args.thumb_entry = none ∧ s.common.generic_ppc = false := by
    rw [← of_ok common,← of_ok args]
    exact ⟨(of_ok entry).symm,rfl⟩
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
  have rootsEmpty : s.macho.syslibroot.val = [] := by
    have h := d.macho
    change bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default = ok s.macho at h
    unfold bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default at h
    obtain ⟨_,roots,h⟩ := bound h
    iterate 28 obtain ⟨_,_,h⟩ := bound h
    rw [← of_ok h]
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,ok.injEq] at roots
    rw [← roots]
    rfl
  have body : s.optimization.args.arm.bare_metal = false ∧ s.optimization.args.oformat = none := by
    rw [← opt]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,by rwa [commonEq],by rwa [commonEq],by rwa [layoutEq],thumb.1,thumb.2,
    body.1,body.2,?_,?_,?_,?_,?_,?_,rootsEmpty,dirs,by rwa [layoutEq]⟩
  · have h := d.link
    unfold bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default at h
    iterate 3 obtain ⟨_,_,h⟩ := bound h
    simp only [bald_args_exports.Reports.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default,bind_ok,ok.injEq] at h
    rw [← h]
    exact ⟨_,rfl⟩
  · have l := d.layout
    change bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default = ok s.elf_layout at l
    unfold bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default at l
    obtain ⟨_,_,l⟩ := bound l
    obtain ⟨_,la,l⟩ := bound l
    iterate 2 obtain ⟨_,_,l⟩ := bound l
    unfold bald_args_elf.LayoutArgs.Insts.CoreDefaultDefault.default at la
    iterate 8 obtain ⟨_,_,la⟩ := bound la
    obtain ⟨_,empty,la⟩ := bound la
    iterate 9 obtain ⟨_,_,la⟩ := bound la
    rw [← of_ok l,← of_ok la]
    exact (of_ok empty).symm
  all_goals rw [← dyn]
  all_goals rfl

#print axioms defaults
end LinkReference.Equivalence.DriverCommandReady
