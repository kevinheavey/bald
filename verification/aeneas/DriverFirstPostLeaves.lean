import DriverFirstState
import DriverParsedStateDirect
import DriverProductionCommand
import CommandSteps

/-! The layout containing the opaque symbol list is returned by the word loop.
The PE and deferred fields stay outside that loop. -/
namespace LinkReference.Equivalence.DriverFirstPost
open Aeneas Aeneas.Std Result bald_args
open DriverFirstState DriverGnuDomain
open LinkReference.Command CommandWords CommandOptions CommandInputs CommandTaken
open BaldStageCommand (First ready parts)
open DriverParsedState hiding argv
open private fixed stripped noExec written staticWord stripWord stackWord outputWords from DriverParsedStatePrefix
open private splitWords suffix from DriverParsedStateDirect

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {σ : Type} [Foreign σ]
  {s t : bald_args_state.ParseState (σ := σ)} {w : bald_args_plain.words.Before (σ := σ)}
  {disk : CoreLink.Files} {strip : Bool} {paths : List String} {line : Slice Str} {n : Usize}

/-- Retain the actual symbol list, a field outside Carries and Quiet.
The private reader lemmas give exact updates for the prefix and an input-only suffix. -/
private theorem symbols (h : Domain disk (argv strip paths)) (start : First s w)
    (texts : List.Forall₂ Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s w line = ok (n,t)) :
    t.elf_layout.args.symbol_order = s.elf_layout.args.symbol_order := by
  let opts := ["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"]
  have short : ∀ f ∈ opts, f.toByteArray.size ≤ 64 := by
    unfold opts
    cases strip <;> simp <;> decide +kernel
  obtain ⟨args,eq,files⟩ := splitWords short texts
  have few : paths.length ≤ U32.max := by
    have bound := bounded h
    simp only [argv,List.length_append] at bound
    rw [U32.max_eq]
    omega
  obtain ⟨same,spare⟩ := BaldStageCommand.starts start (m := 0) ⟨few,by scalar_tac⟩
  let b := fixed (ready s w)
  have ins : Inputs {defaults with flags.static := true} b.input b.stack :=
    ⟨same.inputs.argv,by simp [b,fixed,same.inputs.settings],same.inputs.plain,same.inputs.saved,
      same.inputs.coff,same.inputs.lib,same.inputs.matched,same.inputs.depth,same.inputs.items⟩
  have room : Room b.input b.stack paths.length :=
    ⟨spare.inputs.inputs,spare.inputs.stack,spare.inputs.ordinal,spare.inputs.depth⟩
  rw [← files.length_eq] at room
  have letters := fun p hp => DriverProductionCommand.firstLetter (DriverProductionCommand.operands h p hp)
  have step := staticWord (b := ready s w) rfl same.elf.1 same.elf.2.1
  have result : ∃ u, Reads line.val (ready s w) u ∧
      u.layout.args.symbol_order = s.elf_layout.args.symbol_order := by
    rw [eq]
    dsimp only [opts]
    cases strip
    · obtain ⟨i,last⟩ := suffix files letters (b := written (noExec b)) ins room
      exact ⟨_,reads_one (step _) (reads_two (stackWord b)
        (reads_two (outputWords (b := noExec b) rfl same.elf.1 same.elf.2.1 same.inputs.argv) last)),rfl⟩
    · let c := stripped b
      obtain ⟨i,last⟩ := suffix files letters (b := written (noExec c)) ins room
      exact ⟨_,reads_one (step _) (reads_one (stripWord (b := b) rfl same.elf.1 _)
        (reads_two (stackWord c)
        (reads_two (outputWords (b := noExec c) rfl same.elf.1 same.elf.2.1 same.inputs.argv) last))),rfl⟩
  obtain ⟨u,reads,kept⟩ := result
  obtain ⟨k,len,loop⟩ := reads_loop reads line 0#usize rfl (Nat.zero_le _)
  obtain ⟨_,_,other,_,part⟩ := BaldStageCommand.read_all (line := line) (b := u)
    start.quiet ⟨k,len,by
      unfold bald_args_plain.words.read bald_args_plain.words.read_line
      exact after_ok loop rfl⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (CommandSteps.of_ok (other.symm.trans ran))
  change (parts _).layout.args.symbol_order = _
  rw [part]
  exact kept

theorem retained (h : Domain disk (argv strip paths)) (start : First s w)
    (texts : List.Forall₂ Text line.val (argv strip paths))
    (ran : bald_args_plain.words.start s w line = ok (n,t)) : leaves t = leaves s := by
  have names := symbols h start texts ran
  obtain ⟨incremental,root,native,_,lld,gnu⟩ := start.quiet
  simp only [bald_args_plain.words.start,bald_args_state.ParseState.set_lld,
    bald_args_output_mode.OutputMode.new,bald_args_brackets.InputGroups.new,core.bool.Bool.then_some,
    bald_args_brackets.scan.Ordinal.Insts.CoreDefaultDefault.default,
    bald_args_brackets.LldBrackets.Insts.CoreDefaultDefault.default,
    bald_args_brackets.Position.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,incremental,root,lld,gnu,bind_ok,↓reduceIte,Bool.false_eq_true,
    bald_args_plain.words.front,bald_native_argv.Parse.impl.active,native] at ran
  obtain ⟨⟨_,_,_,_,_,_,_,_,_⟩,_,e⟩ := CommandSteps.bound ran
  cases CommandSteps.of_ok e
  exact congrArg (fun x => Leaves.mk x s.pe s.pe_entry s.last_wins) names

#print axioms retained
end LinkReference.Equivalence.DriverFirstPost
