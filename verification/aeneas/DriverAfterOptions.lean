import DriverAfterOptionsState
import DriverAfterOptionsRead
import DriverProductionCommandScript

/-! The reply boundary is Ok(Continue s), with no unknown options.
parse_options owns the interval between words::start and that reply.
Only the fields read by this continuation have to agree across it.
In particular aux_hash, ignored options and settled diagnostics may differ.
The parse_link caller supplies Some link_info. No assertion here about
finish_options returning or about the other parser personalities. -/
open Aeneas Aeneas.Std Result bald_args
open CommandWords CommandOptions BaldStageCommand
namespace LinkReference.Equivalence.DriverAfterOptions
open DriverProductionCommand DriverGnuDomain
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {σ : Type} [Foreign σ] {disk : CoreLink.Files} {strip : Bool} {paths : List String}
  {s t start : bald_args_state.ParseState (σ := σ)}

theorem toFinish (c : Carries (scanned strip paths) (parts t)) (q : QuietTail (parts t))
    (same : watched s = watched t) : linked s 0 = ok (.call s false true) := by
  obtain ⟨d,gnu,depth⟩ := c.inputs.depth
  have zero : d.val = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq depth))
  have noEm : t.optimization.args.emulation = none := by
    have h : t.optimization.args.emulation.map CommandOptions.code = none := c.more.machine.symm
    exact Option.map_eq_none_iff.mp h
  have std : t.common.information.no_standard_libraries = false := by
    have h : true = !t.common.information.no_standard_libraries := c.more.standard
    simpa using h.symm
  apply DriverAfterOptions.reach
  refine ⟨d,zero,same.trans ?_⟩
  simp only [watched,Prod.mk.injEq]
  exact ⟨congrArg List.length q.tokens,q.consumed,q.dirs,gnu,c.inputs.matched.2,c.elf.1,
    q.error,noEm,q.deferred,q.version,std,q.named,q.short,q.dot⟩

/-- Feed the translated GNU start result at this line to the caller of
finish_options. The actual Continue payload, including the opaque PE
record and every unobserved field, is the state passed by reference. -/
theorem direct (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok start)
    {line : Slice Str} (texts : List.Forall₂ Text line.val (argv strip paths))
    {n : Usize} (run : invoke start line = ok (n,t)) (same : watched s = watched t) :
    n.val = line.val.length ∧ Policy (CommandAsked.asked (parts t)) ∧
    BaldStageCommand.settings (parts t) (argv strip paths) = projected strip paths ∧
    linked s 0 = ok (.call s false true) := by
  obtain ⟨all,c,q⟩ := readQuiet h fresh texts run
  exact ⟨all,policy c,projection c,toFinish c q same⟩

/-- Direct interface for a parser proof returning the translated
words::start call. The incoming dot_addresses value is irrelevant.
Only compare the reply after the assignment in the Continue arm. -/
theorem fromStart (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok start)
    {line : Slice Str} (texts : List.Forall₂ Text line.val (argv strip paths))
    {n : Usize} (run : bald_args_plain.words.start start (before σ) line = ok (n,t))
    (same : watched {s with elf_layout.args.control.dot_addresses := false} = watched t) :
    linked s 0 = ok (.call {s with elf_layout.args.control.dot_addresses := false} false true) := by
  have invoked : invoke start line = ok (n,t) := by
    simp only [invoke,(selected h).2,bind_ok]
    exact run
  have called := (direct h fresh texts invoked same).2.2.2
  rw [query] at called ⊢
  exact called

/-- The strip bit does not control continuation. If the intervening
parser calls preserve that bit, the reached finish argument carries
the strip choice of this command, independently of all other updates. -/
theorem finishStrip (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok start)
    {line : Slice Str} (texts : List.Forall₂ Text line.val (argv strip paths))
    {n : Usize} (run : invoke start line = ok (n,t)) (same : watched s = watched t)
    (kept : s.common.args.strip_all = t.common.args.strip_all) :
    linked s 0 = ok (.call s false true) ∧ s.common.args.strip_all = strip := by
  obtain ⟨_,c,q⟩ := readQuiet h fresh texts run
  refine ⟨toFinish c q same,kept.trans ?_⟩
  have e := congrArg LinkFinish.Options.strip c.finish
  change (if strip then _ else _) = (if t.common.args.strip_all then _ else _) at e
  cases strip <;> cases a : t.common.args.strip_all <;> try rfl
  all_goals simp [a] at e
  split at e <;> cases e

#print axioms fromStart
#print axioms finishStrip
#print axioms toFinish
#print axioms direct
end LinkReference.Equivalence.DriverAfterOptions
