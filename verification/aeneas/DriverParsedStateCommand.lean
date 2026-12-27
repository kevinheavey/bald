import DriverParsedState
import CommandAsked

/-! Preserve the actual parser projections used by the GNU driver.
This uses the command interface on the pinned tree directly. -/
namespace DriverParsedState
open Aeneas Aeneas.Std Result bald_args CommandOptions
open BaldStageCommand (parts ReadAll settings)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Type} [Foreign σ] {s : State σ} {ref : LinkReference.Command.State}

/-- Even the full input/stack and script records are unchanged. -/
theorem projections (s : State σ) (args : List String) :
    CommandAsked.asked (parts (resumed s)) = CommandAsked.asked (parts s) ∧
    settings (parts (resumed s)) args = settings (parts s) args ∧
    (resumed s).input = s.input ∧ (resumed s).input_stack = s.input_stack ∧
    (resumed s).script = s.script ∧
    (resumed s).common.args.no_warnings = s.common.args.no_warnings ∧
    (resumed s).elf_link.z.multiple_definitions = s.elf_link.z.multiple_definitions ∧
    (resumed s).elf_layout = s.elf_layout := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem carried (h : Carries ref (parts s)) : Carries ref (parts (resumed s)) := by
  have m := h.more
  exact ⟨h.inputs,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,
    h.switches,h.loader,kept% m⟩

/-- Join a second derivation from the same call to any ReadAll witness.
This also recovers the exact script state outside the eight-field parts. -/
theorem sameRead {line : Slice Str} {before b n t}
    (read : ReadAll line s before b)
    (run : bald_args_plain.words.start s before line = ok (n,t)) :
    parts t = b ∧ n.val = line.val.length := by
  obtain ⟨k,u,eq,len,view⟩ := read
  rw [run,ok.injEq] at eq
  cases eq
  exact ⟨view,len⟩

#print axioms projections
#print axioms carried
#print axioms sameRead
end DriverParsedState
