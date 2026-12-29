import CommandOptions
import DriverIntakeBothCommand

/-! The two leading GNU options at the real plain parser step, using
its actual default common state. The remaining word handlers and option
settlement are separate. Only their preservation of the two common bits
is needed between the last step here and finish::common_args. -/
namespace LinkReference.Equivalence.DriverIntakeBoth.Args
open Aeneas Aeneas.Std Result bald_args CommandWords CommandOptions CommandTables

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ : Type} [bald_args.Foreign σ]

theorem defaults :
    ∃ c, bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok c ∧
      c.mode = .Gnu (.Executable false) ∧ c.args.strip_all = false ∧ c.args.strip_debug = false := by
  simp [bald_args_state.CommonState.Insts.CoreDefaultDefault.default,std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
    bald_args_common.CommonArgs.Insts.CoreDefaultDefault.default,
    bald_args_threads.Threads.Insts.CoreDefaultDefault.default,
    bald_args_output_mode.OutputMode.Insts.CoreDefaultDefault.default,
    bald_args_state.ordering.Orders.Insts.CoreDefaultDefault.default,
    bald_balanced_order_types.Compression.Insts.CoreDefaultDefault.default,
    bald_balanced_order_types.BalancedOrder.Insts.CoreDefaultDefault.default,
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

def tail : List Str :=
  ["-z","noexecstack","-o","out","a.o","b.o"].map str

def laterWords (b : Bool) := if b then str "-s" :: tail else tail

theorem spell (b : Bool) :
    (words b).map str = str "-static" :: laterWords b := by cases b <;> rfl

private theorem skip {α : Type} {rs : List (String × α)} {word : String}
    (small : ∀ r ∈ rs, r.1.toByteArray.size ≤ 64) (fit : word.toByteArray.size ≤ 64)
    (miss : rs.any (lit word = lit ·.1) = false) : pick rs (str word) = none := by
  rw [str_lit fit]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.any_cons,Bool.or_eq_false_iff] at miss
    rw [pick,str_lit (small r List.mem_cons_self),ite_eq_right (of_decide_eq_false miss.1)]
    exact ih (fun u hu => small u (List.mem_cons_of_mem _ hu)) miss.2

private theorem laterStatic : Later (str "-static") := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply skip <;> decide +kernel
  · apply skip <;> decide +kernel
  · apply skip <;> decide +kernel
  · unfold Free
    rw [str_lit (w := "-static") (by decide +kernel),
      str_lit (w := "-u") (by decide +kernel),
      str_lit (w := "--undefined") (by decide +kernel),
      str_lit (w := "-dynamic-linker") (by decide +kernel),
      str_lit (w := "--dynamic-linker") (by decide +kernel),
      str_lit (w := "-I") (by decide +kernel)]
    decide +kernel
  · apply skip <;> decide +kernel
  · apply skip <;> decide +kernel

def fixed (p : CommandOptions.Bald σ) : CommandOptions.Bald σ :=
  {p with input := {p.input with link_static := true}
          layout := {p.layout with static_mode := p.layout.static_mode || decide (p.input.inputs.length = 0)}
          macho := {p.macho with static_executable := true}}

theorem staticStep (p : CommandOptions.Bald σ)
    (mode : p.common.mode = .Gnu (.Executable false))
    (ld64 : p.macho.ld64_syntax = false) (out : p.macho.output_option = none)
    (ws : List Str) : Took (str "-static") ws p ws (fixed p) := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  have later := laterStatic
  have selected : pick modes (str "-static") = some .Static := by rw [modes,pick,ite_eq_left rfl]
  simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,
    leave_none later.removal,bind_ok,core.str.traits.PartialEqStr.eq,toStr_str,
    later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,
    later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
  simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,selected,
    core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
    bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,
    alloc.vec.Vec.is_empty,core.result.Result.Insts.CoreOpsTry.branch,mode,
    bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.requests,
    bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_pie,
    bald_args_elf.OutputKind.is_shared,fixed]
  rw [← mode]

def afterStrip (b : Bool) (p : CommandOptions.Bald σ) :=
  let q := fixed p
  if b then {q with common := removed q.common .all, link := kept_names q.link .all} else q

/-- No assumption that either strip flag was initially false. -/
theorem prefixSteps (b : Bool) (p : CommandOptions.Bald σ)
    (first : bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok p.common)
    (ld64 : p.macho.ld64_syntax = false) (out : p.macho.output_option = none) :
    (words b).map str = str "-static" :: laterWords b ∧
    Took (str "-static") (laterWords b) p (laterWords b) (fixed p) ∧
    let q := afterStrip b p
    (if b then Took (str "-s") tail (fixed p) tail q else q = fixed p) ∧
      q.input.link_static = true ∧ q.common.args.strip_all = b ∧ q.common.args.strip_debug = false := by
  obtain ⟨c,start,mode,all,debug⟩ := defaults
  rw [first] at start
  have eq : p.common = c := by simpa using start
  subst c
  refine ⟨spell b,staticStep p mode ld64 out _,?_⟩
  cases b
  · exact ⟨rfl,rfl,all,debug⟩
  · have step : Took (str "-s") tail (fixed p) tail (afterStrip true p) :=
      took_removal (a := str "-s") (ws := tail) (b := fixed p) (o := .all)
        (g := .Executable false) (by apply skip <;> decide +kernel)
        (by apply skip <;> decide +kernel) (by rw [removals,pick,ite_eq_left rfl]) mode ld64
    exact ⟨step,rfl,rfl,debug⟩

#print axioms defaults
#print axioms spell
#print axioms staticStep
#print axioms prefixSteps
end LinkReference.Equivalence.DriverIntakeBoth.Args
