import DriverAfterOptionsRead
import DriverParsedStatePrefix
import Batteries.Tactic.OpenPrivate

/-! Read the prefix and file suffix with the caller's exact Before.
Keep the strip choice indexed by argv and isolate all input writes.
In particular no equality of two inactive native parsers is required. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open CommandInputs CommandOptions CommandWords CommandTaken
open BaldStageCommand (First ready parts)
open DriverGnuDomain DriverProductionCommand
open private fixed staticWord stripped stripWord noExec stackWord written outputWords from DriverParsedStatePrefix
open private literal from DriverAfterOptionsRead
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ : Type} [Foreign σ] {disk : CoreLink.Files}
  {paths : List String} {s t : bald_args_state.ParseState (σ := σ)}
  {w : bald_args_plain.words.Before (σ := σ)}

def options (s : bald_args_state.ParseState (σ := σ)) (w : bald_args_plain.words.Before (σ := σ))
    (strip : Bool) :=
  let b := fixed (ready s w)
  written (noExec (if strip then stripped b else b))

private theorem suffix {args : List Str} {b : Bald σ} {ref}
    (texts : List.Forall₂ Text args paths) (files : ∀ p ∈ paths, Direct disk p)
    (inputs : Inputs ref b.input b.stack) (room : Room b.input b.stack paths.length) :
    ∃ v, Reads args b {b with input.inputs := v} := by
  induction texts generalizing b ref with
  | nil => exact ⟨b.input.inputs,.nil⟩
  | @cons a p rest ps text _ ih =>
    have first := firstLetter (files p List.mem_cons_self)
    have file : isFile p = true := by
      have dash : p.startsWith "-" = false := by
        rw [String.startsWith_string_eq_false_iff]
        rintro ⟨xs,e⟩
        rw [← e] at first
        contradiction
      simp [isFile,dash]
    obtain ⟨_,v,made,pushed,next,less⟩ := push_ok' inputs room true (.file text file)
    let b' := {b with input.inputs := v}
    obtain ⟨u,run⟩ := ih (b := b') (fun x m => files x (List.mem_cons_of_mem _ m)) next less
    refine ⟨u,reads_one (word_file (i := b'.input) (file_word text file) ?_) run⟩
    simp [b',bald_args_state.InputState.push_file,
      show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,made,pushed]

private theorem rest {args : List Str} {b : Bald σ} {ref}
    (texts : List.Forall₂ Text args (["-z","noexecstack","-o","out"] ++ paths))
    (files : ∀ p ∈ paths, Direct disk p)
    (inputs : Inputs ref b.input b.stack) (room : Room b.input b.stack paths.length)
    (mode : b.common.mode = .Gnu (.Executable false))
    (ld : b.macho.ld64_syntax = false) (out : b.macho.output_option = none) :
    ∃ v, Reads args b {written (noExec b) with input.inputs := v} := by
  obtain ⟨_,stack,rfl⟩ := literal texts (by decide +kernel)
  obtain ⟨_,output,rfl⟩ := literal stack (by decide +kernel)
  obtain ⟨_,imageWords,rfl⟩ := literal output (by decide +kernel)
  obtain ⟨_,ws,rfl⟩ := literal imageWords (by decide +kernel)
  obtain ⟨v,run⟩ := suffix (b := written (noExec b)) ws files inputs room
  exact ⟨v,reads_two (stackWord b)
    (reads_two (outputWords (b := noExec b) mode ld out inputs.argv) run)⟩

theorem shape {strip : Bool} (domain : Domain disk (argv strip paths)) (first : First s w)
    {line : Slice Str} (texts : List.Forall₂ Text line.val (argv strip paths))
    {k} (ran : bald_args_plain.words.start s w line = ok (k,t)) :
    ∃ v, parts t = {options s w strip with input.inputs := v} := by
  have small : paths.length ≤ U32.max := by
    have := bounded domain
    simp only [argv,List.length_append] at this
    rw [U32.max_eq]
    omega
  obtain ⟨c,r⟩ := BaldStageCommand.starts (m := 0) first ⟨small,Nat.zero_le _⟩
  let b := fixed (ready s w)
  have ins : Inputs {LinkReference.Command.defaults with flags.static := true} b.input b.stack :=
    ⟨c.inputs.argv,by simp [b,fixed,c.inputs.settings],c.inputs.plain,c.inputs.saved,
      c.inputs.coff,c.inputs.lib,c.inputs.matched,c.inputs.depth,c.inputs.items⟩
  have room : Room b.input b.stack paths.length :=
    ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩
  have step := staticWord (b := ready s w) rfl c.elf.1 c.elf.2.1
  have files := operands domain
  have all : ∃ v, Reads line.val (ready s w) {options s w strip with input.inputs := v} := by
    generalize line.val = args at texts ⊢
    cases strip
    · obtain ⟨_,tail,rfl⟩ := literal texts (by decide +kernel)
      obtain ⟨v,run⟩ := rest (b := b) tail files ins room rfl c.elf.1 c.elf.2.1
      exact ⟨v,reads_one (step _) run⟩
    · obtain ⟨_,more,rfl⟩ := literal texts (by decide +kernel)
      obtain ⟨_,tail,rfl⟩ := literal more (by decide +kernel)
      obtain ⟨v,run⟩ := rest (b := stripped b) tail files ins room rfl c.elf.1 c.elf.2.1
      exact ⟨v,reads_one (step _) (reads_one (stripWord (b := b) rfl c.elf.1 _) run)⟩
  obtain ⟨v,all⟩ := all
  obtain ⟨n,len,loop⟩ := reads_loop all line 0#usize rfl (Nat.zero_le _)
  obtain ⟨_,_,eq,_,kept⟩ := BaldStageCommand.read_all (line := line)
    (b := {options s w strip with input.inputs := v}) first.quiet ⟨n,len,by
      unfold bald_args_plain.words.read bald_args_plain.words.read_line
      exact after_ok loop rfl⟩
  rw [ran,ok.injEq] at eq
  cases eq
  exact ⟨v,kept⟩

#print axioms shape
end LinkReference.Equivalence.DriverCommandReady
