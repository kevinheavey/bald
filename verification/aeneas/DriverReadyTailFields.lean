import CommandSteps
import DriverFirstState
import DriverPreFinishState

/-! Recover observations outside CommandEnd.Ready from the translated
constructors and from the write set of words::start and words::front. -/
namespace DriverReadyTail
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence.DriverFirstState
open DriverPreFinish (State Observe)
open BaldStageCommand (First)
open CommandSteps (bound of_ok)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {σ : Type} [Foreign σ] {s t : State σ}
  {w : bald_args_plain.words.Before (σ := σ)} {line : Slice Str} {n : Usize}

/-- These two bits are observations of the actual foreign default
payloads. They are never requested of an independent final state. -/
structure Defaults (obs : Observe σ) (v : Leaves σ) : Prop where
  pe : obs.lldLink v.pe = false
  deferred : obs.empty v.deferred = true

private theorem optimization : ∃ x, bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default = ok x ∧
    x.args.emit_relocs = false ∧ x.args.relax = true ∧ x.args.emulation = none ∧ x.args.print_memory_usage = false ∧
    x.args.balanced_order = DriverPreFinish.blank := by
  simp [bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default,
    bald_args_elf.OptimizationArgs.Insts.CoreDefaultDefault.default,
    bald_args_elf.ArmOptions.Insts.CoreDefaultDefault.default,
    bald_args_elf_formats.Memtag.Insts.CoreDefaultDefault.default,bald_args_elf.FixV4bx.Insts.CoreDefaultDefault.default,
    bald_aarch64_errata_types.Vfp11Fix.Insts.CoreDefaultDefault.default,
    bald_aarch64_errata_types.Stm32l4xxFix.Insts.CoreDefaultDefault.default,
    DriverPreFinish.default_blank,
    bald_call_graph_types.CallGraphProfileSort.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default]

theorem initial (first : First s w) :
    s.common.print_version = false ∧ s.common.information.print_output_format = false ∧
    s.common.orders.elf = (none : Option bald_args_state.ordering.OrderFile) ∧
    s.common.orders.macho.val = [] ∧ s.elf_link.args.verbose = false ∧
    s.optimization.args.emulation = none ∧ s.elf_dynamic.args.filter.val = [] ∧
    s.elf_dynamic.args.auxiliary.val = [] ∧
    s.common.orders.balanced = DriverPreFinish.blank ∧
    s.optimization.args.balanced_order = DriverPreFinish.blank ∧
    s.common.orders.temporal_profile = none := by
  have d := first.parts
  have c := d.common
  change bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok s.common at c
  unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at c
  iterate 4 obtain ⟨_,_,c⟩ := bound c
  obtain ⟨_,orders,c⟩ := bound c
  obtain ⟨_,_,c⟩ := bound c
  obtain ⟨_,info,c⟩ := bound c
  have l := d.link
  change bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default = ok s.elf_link at l
  unfold bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default at l
  obtain ⟨_,a,l⟩ := bound l
  iterate 3 obtain ⟨_,_,l⟩ := bound l
  unfold bald_args_elf.LinkingArgs.Insts.CoreDefaultDefault.default at a
  obtain ⟨_,bit,a⟩ := bound a
  iterate 18 obtain ⟨_,_,a⟩ := bound a
  obtain ⟨_,o,_,_,em,_,blank⟩ := optimization
  obtain ⟨_,dy,_,_,_,_,_,_,_,filter,aux,_⟩ := CommandStart.dynamic (σ := σ)
  have eo : _ = s.optimization := of_ok (o.symm.trans d.optimization)
  have ed : _ = s.elf_dynamic := of_ok (dy.symm.trans d.dynamic)
  rw [← of_ok c,← of_ok l,← of_ok a,← eo,← ed]
  simp only [bald_args_state.ordering.Orders.Insts.CoreDefaultDefault.default,
    DriverPreFinish.default_blank,core.default.DefaultBool.default,
    bald_args_state.ordering.Requests.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at orders
  simp only [bald_args_gnu_defaults.Information.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    bind_ok,ok.injEq] at info
  rw [← orders,← info]
  exact ⟨rfl,rfl,rfl,rfl,(of_ok bit).symm,em,filter,aux,rfl,blank,rfl⟩

/-- None of these three fields is a component of BaldStageCommand.parts.
Only the read tuple is replaced after the translated front call. -/
theorem frame (first : First s w)
    (ran : bald_args_plain.words.start s w line = ok (n,t)) :
    t.pe = s.pe ∧ t.last_wins = s.last_wins ∧ t.pe_size_errors = ⟨none,none⟩ := by
  have h := first.fresh
  unfold bald_args_state.ParseState.Insts.CoreDefaultDefault.default at h
  iterate 11 obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,sizes,h⟩ := bound h
  iterate 4 obtain ⟨_,_,h⟩ := bound h
  have empty : s.pe_size_errors = ⟨none,none⟩ := by
    rw [← of_ok h]
    simp only [bald_args_state.pe_sizes.SizeErrors.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at sizes
    exact sizes.symm
  obtain ⟨incremental,root,native,_,lld,gnu⟩ := first.quiet
  simp only [bald_args_plain.words.start,bald_args_state.ParseState.set_lld,
    bald_args_output_mode.OutputMode.new,bald_args_brackets.InputGroups.new,core.bool.Bool.then_some,
    bald_args_brackets.scan.Ordinal.Insts.CoreDefaultDefault.default,
    bald_args_brackets.LldBrackets.Insts.CoreDefaultDefault.default,
    bald_args_brackets.Position.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,incremental,root,lld,gnu,bind_ok,↓reduceIte,Bool.false_eq_true,
    bald_args_plain.words.front,bald_native_argv.Parse.impl.active,native] at ran
  obtain ⟨⟨_,_,_,_,_,_,_,_,_⟩,_,eq⟩ := bound ran
  cases of_ok eq
  exact ⟨rfl,rfl,empty⟩

#print axioms initial
#print axioms frame
end DriverReadyTail
