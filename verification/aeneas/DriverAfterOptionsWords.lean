import CommandTaken
import BaldStageCommand

/-! A frame for the fields outside Carries read after parse_options.
Use the exact results of the translated steps on the direct line. -/
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Command CommandOptions CommandWords CommandTaken CommandInputs
open CommandRead CommandTables
namespace LinkReference.Equivalence.DriverAfterOptions

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {σ : Type} [Foreign σ] {b : Bald σ}

structure QuietTail (b : Bald σ) : Prop where
  tokens : b.input.native_argv.tokens.val = []
  consumed : b.input.native_argv.consumed.val = 0
  dirs : b.input.default_dirlist = none
  error : b.optimization.emulation_error = none
  deferred : b.common.deferred_print = none
  version : b.common.print_version = false
  named : b.layout.named_address_error = none
  short : b.layout.short_address_errors.val = [none,none,none]
  dot : b.layout.args.control.dot_addresses = false

private theorem tables {w : String} (small : w.toByteArray.size ≤ 64) :
    pick scopes (lit w) = scopes.lookup w ∧ pick sections (lit w) = sections.lookup w ∧
    pick modes (lit w) = modes.lookup w ∧ pick CommandOptions.operands (lit w) = CommandOptions.operands.lookup w ∧
    pick removals (lit w) = removals.lookup w ∧ pick settings (lit w) = settings.lookup w ∧
    pick names (lit w) = names.lookup w := by
  have z6 : ∀ r ∈ settings, r.1.toByteArray.size ≤ 64 := by simp only [settings,List.forall_mem_cons]; decide +kernel
  have z7 : ∀ r ∈ names, r.1.toByteArray.size ≤ 64 := by simp only [names,List.forall_mem_cons]; decide +kernel
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have h := text_lit small
  exact ⟨pick_text (fun r m => (short_words.1 r m).trans max) h,
    pick_text (fun r m => (short_words.2.1 r m).trans max) h,
    pick_text (fun r m => (short_words.2.2.1 r m).trans max) h,
    pick_text (fun r m => (short_words.2.2.2.1 r m).trans max) h,
    pick_text (fun r m => (short_words.2.2.2.2 r m).trans max) h,
    pick_text (fun r m => (z6 r m).trans max) h,pick_text (fun r m => (z7 r m).trans max) h⟩

def staticWord (b : Bald σ) : Bald σ :=
  {b with
    input.link_static := true
    macho.static_executable := true
    layout.static_mode := b.layout.static_mode || decide (b.input.inputs.length = 0)}

theorem staticStep (mode : b.common.mode = .Gnu (.Executable false))
    (ld64 : b.macho.ld64_syntax = false) (out : b.macho.output_option = none) (next : Option Str) :
    reading (lit "-static") next b = ok (CommandTaken.packed 1#usize (staticWord b)) := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := tables (w := "-static") (by decide +kernel)
  have later : Later (lit "-static") := ⟨q1,q2,q5,free_none q4,q6,q7⟩
  have p : pick modes (lit "-static") = some .Static := q3
  apply word_alone (by decide +kernel)
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,
    bind_ok,core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,
    later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
  have whole : bald_args_output_mode.OutputMode.relocatable (.Gnu (.Executable false)) = ok false := by
    simp [bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,
      bald_args_elf.OutputKind.is_relocatable]
  have same : {b.common with mode := .Gnu (.Executable false)} = b.common := by rw [← mode]
  simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,mode,
    core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
    bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,whole,
    alloc.vec.Vec.is_empty,core.result.Result.Insts.CoreOpsTry.branch,staticWord,same]

def stripWord (b : Bald σ) : Bald σ :=
  {b with common := removed b.common .all, link := kept_names b.link .all}

theorem stripStep (mode : b.common.mode = .Gnu (.Executable false))
    (ld64 : b.macho.ld64_syntax = false) (next : Option Str) :
    reading (lit "-s") next b = ok (CommandTaken.packed 1#usize (stripWord b)) := by
  obtain ⟨q1,q2,_,_,q5,_,_⟩ := tables (w := "-s") (by decide +kernel)
  exact word_alone (by decide +kernel) (took_removal (o := .all) q1 q2 q5 mode ld64)

theorem stackStep (b : Bald σ) : ∃ link, reading (lit "-z") (some (lit "noexecstack")) b =
    ok (CommandTaken.packed 2#usize {b with link}) := by
  have p : switches.lookup "noexecstack" = some (some (.ExecutableStack,false)) := rfl
  have knownZ := CommandKeywords.set_steps (text_lit (w := "noexecstack") (by decide +kernel))
    (by decide +kernel) b.link
  have different (n : String) (small : n.toByteArray.size ≤ 64) (ne : "noexecstack" ≠ n) :
      lit "noexecstack" ≠ str n := by
    rw [str_lit small,Ne,lit_eq (by decide +kernel) small]
    exact ne
  apply Exists.intro
  apply word_keyword
  simp only [bald_args_z_words.set,core.str.traits.PartialEqStr.eq,toStr_str,
    different "text" (by decide) (by decide),different "notext" (by decide) (by decide),
    different "textoff" (by decide) (by decide),
    decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
  rw [knownZ,p]
  simp only [Option.join_some,bald_args_z_switches.Switch.set,bind_ok]
  rfl

def outputWord (b : Bald σ) (x : Str) : Bald σ :=
  {b with common.args.output := x.val, common.args.output_explicit := true}

theorem outputStep (mode : b.common.mode = .Gnu (.Executable false))
    (ld64 : b.macho.ld64_syntax = false) (out : b.macho.output_option = none)
    (inactive : b.input.native_argv.active = false) (x : Str) :
    reading (lit "-o") (some x) b = ok (CommandTaken.packed 2#usize (outputWord b x)) := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := tables (w := "-o") (by decide +kernel)
  have p : pick CommandOptions.operands (lit "-o") = some .output := q4
  have free := not_forced p nofun nofun nofun
  have later : Later (lit "-o") := ⟨q1,q2,q5,free,q6,q7⟩
  have no : pick modes (lit "-o") = none := q3
  apply word_value (by decide +kernel)
  intro I it j reads
  obtain ⟨j',step,rest⟩ := reads_next reads
  refine ⟨j',rest,?_⟩
  have route := route_value it (g := .Executable false) no p rfl free step
  simp [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,
    toStr_str,free.1,free.2.1,free.2.2.1,free.2.2.2.1,free.2.2.2.2,parse_setting,later.setting,
    parse_named,later.named,ld64,out,gnu,mode,route,output_path inactive,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,outputWord]

#print axioms staticStep
#print axioms stripStep
#print axioms stackStep
#print axioms outputStep
end LinkReference.Equivalence.DriverAfterOptions
