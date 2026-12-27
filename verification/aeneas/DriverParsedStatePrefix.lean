import BaldStageCommand

/-! Execute the fixed GNU words on the translated reader. Keep the exact
state for the file loop, including fields outside CommandOptions.Carries. -/
namespace DriverParsedState
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs
open CommandOptions CommandLine CommandRead CommandTaken
open BaldStageCommand (First ready)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {σ : Type} [Foreign σ]

private theorem picks {a w} (h : Text a w) : pick scopes a = scopes.lookup w ∧
    pick sections a = sections.lookup w ∧ pick modes a = modes.lookup w ∧
    pick operands a = operands.lookup w ∧ pick removals a = removals.lookup w ∧
    pick settings a = settings.lookup w ∧ pick names a = names.lookup w := by
  have small : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have s : ∀ r ∈ settings, r.1.toByteArray.size ≤ 64 := by
    simp only [settings,List.forall_mem_cons]; decide +kernel
  have n : ∀ r ∈ names, r.1.toByteArray.size ≤ 64 := by
    simp only [names,List.forall_mem_cons]; decide +kernel
  exact ⟨pick_text (fun r m => (short_words.1 r m).trans small) h,
    pick_text (fun r m => (short_words.2.1 r m).trans small) h,
    pick_text (fun r m => (short_words.2.2.1 r m).trans small) h,
    pick_text (fun r m => (short_words.2.2.2.1 r m).trans small) h,
    pick_text (fun r m => (short_words.2.2.2.2 r m).trans small) h,
    pick_text (fun r m => (s r m).trans small) h,pick_text (fun r m => (n r m).trans small) h⟩

private def fixed (b : Bald σ) : Bald σ :=
  { b with input.link_static := true
           layout.static_mode := b.layout.static_mode || decide (b.input.inputs.length = 0)
           macho.static_executable := true }

private theorem staticWord {b : Bald σ} (mode : b.common.mode = .Gnu (.Executable false))
    (ld64 : b.macho.ld64_syntax = false) (out : b.macho.output_option = none) (next : Option Str) :
    reading (lit "-static") next b = ok (packed 1#usize (fixed b)) := by
  have row : ("-static",.Static) ∈ kinds := List.mem_cons_self
  obtain ⟨p1,p2,p5,p3,p6,p7,p4,_⟩ := kind_only row
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks (text_lit (w := "-static") (by decide +kernel))
  have later : Later (lit "-static") :=
    ⟨q1.trans p1,q2.trans p2,q5.trans p5,free_none (q4.trans p3),q6.trans p6,q7.trans p7⟩
  have p := q3.trans p4
  refine word_alone (whole_words.2.2.2.1 _ row) ?_
  intro I it j stream
  refine ⟨j,stream,?_⟩
  simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,
    leave_none later.removal,bind_ok,core.str.traits.PartialEqStr.eq,toStr_str,
    later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,
    parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
  simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,
    core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
    bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,
    core.result.Result.Insts.CoreOpsTry.branch,bald_args_output_mode.OutputMode.lld,
    alloc.vec.Vec.is_empty,mode,fixed,bald_args_output_mode.OutputMode.relocatable,
    bald_args_output_mode.OutputMode.requests,bald_args_output_mode.Gnu.kind,
    bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,bald_args_elf.OutputKind.is_relocatable]
  rw [← mode]

private def stripped (b : Bald σ) : Bald σ :=
  { b with common := removed b.common .all, link := kept_names b.link .all }

private theorem stripWord {b : Bald σ} (mode : b.common.mode = .Gnu (.Executable false))
    (ld64 : b.macho.ld64_syntax = false) (next : Option Str) :
    reading (lit "-s") next b = ok (packed 1#usize (stripped b)) := by
  have row : removals.lookup "-s" = some .all := rfl
  have mem := lookup_mem row
  obtain ⟨p1,p2⟩ := removal_only mem
  obtain ⟨q1,q2,_,_,q5,_⟩ := picks (text_lit (w := "-s") (by decide +kernel))
  refine word_alone (whole_words.2.2.1 _ mem) ?_
  intro I it j stream
  exact took_removal (q1.trans p1) (q2.trans p2) (q5.trans row) mode ld64 it j stream

private def noExec (b : Bald σ) : Bald σ :=
  { b with link.z.execstack := some false, link.z.flags.nognustack := false }

private theorem stackWord (b : Bald σ) :
    reading (lit "-z") (some (lit "noexecstack")) b = ok (packed 2#usize (noExec b)) := by
  refine word_keyword (link := (noExec b).link) ?_
  have ne : lit "noexecstack" ≠ str "text" ∧ lit "noexecstack" ≠ str "notext" ∧
      lit "noexecstack" ≠ str "textoff" := by
    rw [str_lit (w := "text") (by decide +kernel),str_lit (w := "notext") (by decide +kernel),
      str_lit (w := "textoff") (by decide +kernel)]
    decide +kernel
  have found := CommandKeywords.set_steps (text_lit (w := "noexecstack") (by decide +kernel))
    (by decide +kernel) b.link
  have switch : switches.lookup "noexecstack" = some (some (.ExecutableStack,false)) := rfl
  simp only [bald_args_z_words.set,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,
    ne.1,ne.2.1,ne.2.2,decide_false,Bool.false_eq_true,↓reduceIte,found,switch,Option.join_some,
    bald_args_z_switches.Switch.set]
  rfl

private def written (b : Bald σ) : Bald σ :=
  { b with common.args.output := (lit "out").val, common.args.output_explicit := true }

private theorem outputWords {b : Bald σ} (mode : b.common.mode = .Gnu (.Executable false))
    (ld64 : b.macho.ld64_syntax = false) (out : b.macho.output_option = none)
    (inactive : b.input.native_argv.active = false) :
    reading (lit "-o") (some (lit "out")) b = ok (packed 2#usize (written b)) := by
  have row : operands.lookup "-o" = some .output := rfl
  have mem := lookup_mem row
  obtain ⟨p1,p2,p3,p5,p6,p7⟩ := value_only mem
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks (text_lit (w := "-o") (by decide +kernel))
  have p := q4.trans row
  have later := not_forced p nofun nofun nofun
  refine word_value (whole_words.2.2.2.2.1 _ mem) ?_
  intro I it j stream
  obtain ⟨j',step,rest⟩ := reads_next stream
  refine ⟨j',rest,?_⟩
  have route := route_value it (g := .Executable false) (q3.trans p5) p rfl later step
  simp [bald_args_plain.step,parse_scope,q1.trans p1,select_sections_eq,q2.trans p2,leave_none (q5.trans p3),
    toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2.1,later.2.2.2.2,parse_setting,q6.trans p6,
    parse_named,q7.trans p7,ld64,out,gnu,mode,route,output_path inactive,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,written]

/-- No precomputed state or presumed step at any of the GNU switches.
Only the file suffix remains to be read. -/
theorem prefixed {s : bald_args_state.ParseState (σ := σ)} {w} (first : First s w)
    (strip : Bool) (args : List Str) (small : args.length ≤ U32.max) :
    ∃ b, (∀ last, Reads args b last →
      Reads ((["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"]).map lit ++ args)
        (ready s w) last) ∧
    (∃ state, Inputs state b.input b.stack) ∧ Room b.input b.stack args.length ∧
    b.link.reports = s.elf_link.reports ∧ b.dynamic.exports = s.elf_dynamic.exports ∧
    b.layout.args.package_metadata = s.elf_layout.args.package_metadata ∧
    b.common.information.output_format = s.common.information.output_format ∧
    b.common.args.no_warnings = s.common.args.no_warnings ∧
    b.common.args.fatal_warnings = s.common.args.fatal_warnings ∧
    b.layout.args.control.short_segment_starts = s.elf_layout.args.control.short_segment_starts ∧
    b.common.mode = .Gnu (.Executable false) := by
  obtain ⟨same,spare⟩ := BaldStageCommand.starts first (m := 0) ⟨small,by scalar_tac⟩
  have ld64 := same.elf.1
  have out := same.elf.2.1
  have mode : (ready s w).common.mode = .Gnu (.Executable false) := rfl
  have st := staticWord mode ld64 out
  have flags := same.inputs
  have input : Inputs {defaults with flags.static := true} (fixed (ready s w)).input (ready s w).stack :=
    ⟨flags.argv,by simp [fixed,flags.settings],flags.plain,flags.saved,flags.coff,flags.lib,
      flags.matched,flags.depth,flags.items⟩
  have room := spare.inputs
  have enough : Room (fixed (ready s w)).input (ready s w).stack args.length :=
    ⟨room.inputs,room.stack,room.ordinal,room.depth⟩
  cases strip
  · let b := fixed (ready s w)
    refine ⟨written (noExec b),fun _ rest => ?_,⟨_,input⟩,enough,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact reads_one (st _) (reads_two (stackWord b)
      (reads_two (outputWords (b := noExec b) rfl ld64 out flags.argv) rest))
  · let b := stripped (fixed (ready s w))
    refine ⟨written (noExec b),fun _ rest => ?_,⟨_,input⟩,enough,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact reads_one (st _) (reads_one (stripWord (b := fixed (ready s w)) rfl ld64 _)
      (reads_two (stackWord b) (reads_two (outputWords (b := noExec b) rfl ld64 out flags.argv) rest)))

#print axioms prefixed
end DriverParsedState
