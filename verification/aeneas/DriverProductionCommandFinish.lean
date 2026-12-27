import DriverProductionCommand
import CommandEnd

/-! Keep the same policy through require_entry, common_args, and
build_elf_args. Ready describes the state handed to finish after the
untranslated settle_front and driver code. No settings agreement,
reference opening, or reference success is needed. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open Aeneas Aeneas.Std Result bald_args
open CoreLink (Files)
open DriverGnuDomain CommandOptions CommandHanded

variable {σ R : Type} [Foreign σ] {disk : Files} {paths : List String} {strip : Bool}

theorem finish {b : Bald σ} (c : Carries (scanned strip paths) b)
    {s : bald_args_state.ParseState (σ := σ)} (ready : CommandEnd.Ready s b)
    {I : bald_args_finish.Rest (σ := σ) R} {g : bald_args_finish.Grammar}
    (gnu : g.gnu = true) (elf : g.elf = true) {r r' : R} {out}
    (run : bald_args_finish.finish I s g r = ok (.Ok out,r')) :
    out.common.allow_multiple_def = false ∧ out.common.no_warnings = false ∧
    out.elf.layout.gc_sections = false ∧ out.elf.layout.section_ordering_script = none ∧
    ∃ now, told ⟨out.common,out.elf⟩ b.dynamic.args.dynamic_data = ok now ∧ Policy now := by
  obtain ⟨u,ends⟩ := CommandSteps.finish_view ready.simple ready.targets gnu elf run
  obtain ⟨states,kind,left,debug,hash,dirs,made,errors,lib,o,done,fragment,built,last⟩ :=
    CommandEnd.finished ready ends
  obtain ⟨more,p,_⟩ := CommandFinish.Finished.passed c done
  obtain ⟨other,built',hands⟩ := handed (s := states) (by rw [done.z]; exact c.elf.2.2)
    kind left debug hash dirs u.input.link_static u.input.as_needed
  obtain rfl : made = other := by simpa using built.symm.trans built'
  have whole : partly b.common.mode = false := congrArg LinkFinish.Options.relocatable c.finish.symm
  have seen := told_same c rfl whole p hands
  have order : made.layout.section_ordering_script = none := by rw [hands.layout]; exact fragment
  have off : made.layout.gc_sections = false := by rw [hands.layout]; exact done.kept.gc.trans c.gc
  rw [last order]
  refine ⟨?_,p.hidden.trans c.more.quiet.symm,off,order,_,seen,?_⟩
  · rw [p.multiple,c.more.multiple]; rfl
  · obtain ⟨a,b,c,d,e,f,g,h⟩ := policy c
    exact ⟨a,b,c,d,e,f,g,h⟩

/-- The state related by Ready has to come from this very line. -/
theorem handedPolicy (d : CommandClaim.Driver σ) (h : Domain disk (argv strip paths))
    {b : Bald σ} {dirs} (taken : CommandClaim.Took d disk (argv strip paths) b dirs)
    {s : bald_args_state.ParseState (σ := σ)} (ready : CommandEnd.Ready s b)
    {I : bald_args_finish.Rest (σ := σ) R} {g : bald_args_finish.Grammar}
    (gnu : g.gnu = true) (elf : g.elf = true) {r r' : R} {out}
    (run : bald_args_finish.finish I s g r = ok (.Ok out,r')) :
    ∃ now, told ⟨out.common,out.elf⟩ b.dynamic.args.dynamic_data = ok now ∧ Policy now := by
  obtain ⟨_,took,c,_⟩ := read d h
  obtain ⟨rfl,_⟩ := taken.unique took
  exact (finish c ready gnu elf run).2.2.2.2

#print axioms finish
#print axioms handedPolicy
end LinkReference.Equivalence.DriverProductionCommand
