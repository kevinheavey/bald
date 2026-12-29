import DriverPostDefaults

namespace DriverPostDefaults
open Aeneas Aeneas.Std Result bald_args
open DriverPostApply (applied)
open DriverParsedState (State)
open bald_args_tables.choice (Choice)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def globals := [7,11,13]
private def discarded := [some [false,true],none]

/-- The same state feeds the option reader, the build witness, and the
closure projection. Both settings of -s have a witness. -/
theorem inhabited (strip : Bool) :
    ∃ s n t out, DriverFrontJoined.Joined strip s n t ∧
      bald_args_finish.build CommandCases.quiet
        (DriverOptionsFinish.written (DriverParsedState.resumed t)) gnu ()
        (.Executable,false) none ⟨none,none⟩ = ok (.Ok out,()) ∧
      (handoff ⟨out.common,out.elf⟩ true).bind
        (fun c => applied Nat c globals discarded) = some ([],globals,discarded) := by
  obtain ⟨s,n,t,j,_,_,_,build,_⟩ := pc strip
  obtain ⟨out,run,h⟩ := build none ⟨none,none⟩
  refine ⟨s,n,t,out,j,run,?_⟩
  rw [h.handed,Option.bind_some,h.result]

section
variable {σ : Type} [Foreign σ]

/-- Explicit --icf=all changes the actual choice and IcfRequest.
The quiet projection is partial. None is not a Rust rejection. -/
theorem enabled (s : State σ) :
    Choice.parse (toStr "--icf") (toStr "all") = ok (some (.Folding .All)) ∧
    Choice.set (.Folding .All) s.input s.common s.elf_layout s.elf_link =
      ok (s.input,{s.common with icf := .Mode .All},s.elf_layout,s.elf_link) ∧
    bald_args_state.IcfRequest.mode (.Mode .All) = ok .All ∧
    ¬ Plain {s with common.icf := .Mode .All} := by
  refine ⟨?_,rfl,rfl,fun h => ?_⟩
  · have ne : CommandWords.str "--icf" ≠ CommandWords.str "--image-base" ∧
        CommandWords.str "--icf" ≠ CommandWords.str "-Ttext-segment" ∧
        CommandWords.str "--icf" ≠ CommandWords.str "-Ttext" ∧
        CommandWords.str "--icf" ≠ CommandWords.str "-Tdata" ∧
        CommandWords.str "--icf" ≠ CommandWords.str "-Tbss" ∧
        CommandWords.str "all" ≠ CommandWords.str "none" ∧
        CommandWords.str "all" ≠ CommandWords.str "safe" := by
      simp only [CommandWords.str_lit (w := "--icf") (by decide +kernel),
        CommandWords.str_lit (w := "--image-base") (by decide +kernel),
        CommandWords.str_lit (w := "-Ttext-segment") (by decide +kernel),
        CommandWords.str_lit (w := "-Ttext") (by decide +kernel),
        CommandWords.str_lit (w := "-Tdata") (by decide +kernel),
        CommandWords.str_lit (w := "-Tbss") (by decide +kernel),
        CommandWords.str_lit (w := "all") (by decide +kernel),
        CommandWords.str_lit (w := "none") (by decide +kernel),
        CommandWords.str_lit (w := "safe") (by decide +kernel)]
      decide +kernel
    obtain ⟨a,b,c,d,e,f,g⟩ := ne
    simp [a,b,c,d,e,f,g,CommandWords.toStr_str,Choice.parse,bald_args_tables.choice.folding,core.str.traits.PartialEqStr.eq,
      core.option.Try.branch]
  · cases h.icf

theorem gcEnabled (s : State σ) :
    bald_args_plain.select_sections s.elf_layout (toStr "--gc-sections") =
      ok (true,{s.elf_layout with args.gc_sections := true}) ∧
    ¬ Plain {s with elf_layout.args.gc_sections := true} := by
  refine ⟨?_,fun h => ?_⟩
  · simp [bald_args_plain.select_sections,core.str.traits.PartialEqStr.eq]
  · cases h.gc

theorem outside {a : bald_args_elf.LinkArgs (σ := σ)} (h : Off a) :
    adjusted a true (some true) false = none ∧
    adjusted a false none true = none ∧
    adjusted {a with elf.dynamic.version_exports_section := some "V"} true none false = none ∧
    applied Nat (capture {a with common.icf := .All}) globals discarded = none ∧
    applied Nat (capture {a with elf.linking.no_define_common := true}) globals discarded = none := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [adjusted,h.lld,h.script,h.version]; rfl
  · rw [adjusted,h.lld,h.script,h.version]; rfl
  · simp only [adjusted,h.lld,h.script]; rfl
  · simp only [capture,h.define_,h.kind,h.names,h.counts,h.lld,h.gc,Option.map_none]; rfl
  · rfl

end
#print axioms inhabited
#print axioms enabled
#print axioms gcEnabled
#print axioms outside
end DriverPostDefaults
