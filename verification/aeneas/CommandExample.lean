import CommandComplete
import CommandEnd
import CommandWitness
import Evaluate
import OwnedText

/-! Bald's own parser on one real command, from its first state to the options of the link. So the hypotheses of the theorems about the parser hold together. The command is that
of `CommandWitness` with `--defsym`, and a second one links a static program. -/
open Aeneas Aeneas.Std Result
open bald_args LinkReference
open LinkReference.Command (State)
open CoreLink (Snapshot)
open SystemLink.Stages (Settings)
open CommandWords CommandOptions CommandAsked CommandWitness
namespace CommandExample
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_def first : (bald_args_state.ParseState.Insts.CoreDefaultDefault.default : Result (bald_args_state.ParseState (σ := Unit)))

def line : Slice Str := .from [toStr "-z",toStr "relro",toStr "--hash-style=gnu",toStr "--build-id",toStr "--eh-frame-hdr",toStr "-m",toStr "elf_x86_64",
  toStr "-shared",toStr "--defsym",toStr "x=5",toStr "-o",toStr "a.so",toStr "-z",toStr "noexecstack",toStr "a.o"] (by simp; scalar_tac)

def before : bald_args_plain.words.Before (σ := Unit) := ⟨none,none,none,⟨false,.new _,0#usize⟩,.new _,false,true⟩

run_def taken : bald_args_plain.words.start first before line

def requests : core.iter.traits.iterator.Iterator (List bald_args_exports.Export) bald_args_exports.Export where
  next xs := ok (xs.head?,xs.tail)

/-- No request of the command needs a file. -/
def files : bald_args_plain.settle.Files (σ := Unit) Unit Unit where
  versions _ _ t := ok (.Err (),(),t)
  names _ _ l := ok (.Err (),(),l)
  place _ o _ _ := ok ((),o)

run_def settled : bald_args_plain.settle.settle requests files taken.2.elf_dynamic.exports.val () taken.2.elf_dynamic (.new _)

def state : bald_args_state.ParseState (σ := Unit) := {taken.2 with elf_dynamic := settled.2.2.1}

/-- What the last steps need from outside. Nothing is wrong with the command. -/
def rest : bald_args_finish.Rest (σ := Unit) Unit where
  thumb _ c := ok (c,())
  formats _ s := ok (.Ok (),s,())
  lld _ s := ok (.Ok (),s,())
  startup _ s := ok (s,())
  bare_metal _ s := ok (s,())
  scripts _ s := ok (.Ok (),s,())
  arrange _ s := ok (.Ok (),s,())
  output_format _ s := ok (.Ok (),s,())
  script_entry _ s := ok (s,())
  fragment _ e := ok (.Ok (),(),e)
  safe_thunks _ m := ok (.Ok (),(),m)
  mode_error _ _ _ := ok ((),())
  check _ _ := ok (.Ok (),())
  check_words _ _ := ok (.Ok (),())
  check_pages _ _ := ok (.Ok (),())
  check_bundle _ _ := ok (.Ok (),())
  check_inputs _ _ := ok (.Ok (),())
  check_link _ _ := ok (.Ok (),())
  style_error _ _ := ok ((),())
  incremental _ _ := ok (none,())
  address _ _ := ok (false,())
  replaces _ _ := ok (false,())
  position _ _ := ok (⟨0#usize,false,false,false,false,false⟩,())
  warnings _ _ _ z s m := ok (.Ok (),(),z,s,m)
  definitions _ o _ := ok ((),o)
  static_inputs _ v := ok (v,())
  version_script _ _ _ := ok (.Err (),())
  default_version _ _ _ _ := ok ((),())
  input_paths _ i _ _ _ := ok (i,())
  outputs _ o _ _ _ _ := ok ((o,⟨none,none⟩),())
  map_file _ p _ := ok (p,())
  pe _ p _ _ _ _ := ok (.Ok (),(),p)
  out_implib _ _ := ok (none,())

run_def out : bald_args_finish.finish rest state ⟨true,true,false⟩ ()

/-! ## The Lean linker on the same command -/

def words : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-shared","--defsym","x=5","-o","a.so","-z","noexecstack","a.o"]

theorem texts : List.Forall₂ Text line.val words := by
  rw [line,Slice.from_val]
  repeat first | exact .nil | refine .cons (OwnedText.owned _ _) ?_

/-- `r` is a value for which `p` holds. -/
def holds {ε α : Type} (r : Except ε α) (p : α → Bool) : Bool := match r with | .ok x => p x | .error _ => false

theorem of_holds {ε α : Type} {r : Except ε α} {p : α → Bool} (h : holds r p = true) : ∃ x, r = .ok x ∧ p x = true := by
  cases r with
  | ok x => exact ⟨x,rfl,h⟩
  | error _ => cases h

/-- What `CommandAsked.agrees` asks of the job, and that nobody names an entry point. -/
def right (j : Command.Job) : Bool :=
  j.loading.magic == .demand && j.loading.starts.isEmpty &&
    holds ((System.opened j : Snapshot _).run disk) fun x =>
      holds (System.informed j x.2.1 x.2.2) fun own => own.machine == .x86 && !own.needsEntry && own.entry.isNone

theorem read_words : holds ((Command.interpret words : Snapshot _).run disk) (fun s => right s.job) = true := by decide +kernel

theorem same_words : (match (CoreLink.Command.expand .gnu 16 words : Snapshot _).run disk with
    | .ok ws => ws == words
    | .error _ => false) = true := by decide +kernel

theorem expands : (CoreLink.Command.expand .gnu 16 words : Snapshot _).run disk = .ok words := by
  have := same_words
  split at this
  · rename_i e; rw [e,eq_of_beq this]
  · cases this

/-- The state after the words. -/
abbrev b : Bald Unit := BaldStageCommand.parts taken.2

theorem started : BaldStageCommand.First first before := ⟨first_run,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Both programs read the command to its end, and keep the same options. -/
theorem carried : ∃ (t : State) (own : SystemLink.Options) (f : LinkFinish.Options), Carries t b ∧ t.job.loading.magic = .demand ∧
    (asked b).Agrees own f ∧ own.needsEntry = false ∧ own.entry = none := by
  obtain ⟨u,read,good⟩ := of_holds read_words
  simp only [right,Bool.and_eq_true] at good
  obtain ⟨⟨magic,starts⟩,opened⟩ := good
  obtain ⟨⟨src,o,inputs⟩,opens,opened⟩ := of_holds opened
  obtain ⟨own,informed,opened⟩ := of_holds opened
  simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at opened
  obtain ⟨⟨x86,needs⟩,entry⟩ := opened
  obtain ⟨ws,spelled⟩ : ∃ ws, CommandSpelled.Spelled words ws :=
    (Option.isSome_iff_exists.mp (by decide +kernel)).imp fun _ => CommandSpelled.of_spell
  have small : (words.map fun w => 2 + w.utf8ByteSize).sum ≤ 2^16 := by decide +kernel
  have short := CommandClaim.spelled_short spelled (by simp only [words]; scalar_tac) (small.trans (by scalar_tac))
  obtain ⟨t,parsed,finished⟩ := BaldStageCommand.accepted_steps expands spelled read
  have plain := CommandPlain.plain (CommandSpelled.covered spelled) parsed CommandPlain.start_plain
  obtain ⟨⟨more,job⟩,_⟩ := CommandPlain.finish_job plain.2.2.2.2.2 finished
  obtain ⟨b',⟨n,s,run,_,same⟩,h,closed,_⟩ := BaldStageCommand.command spelled texts parsed short started
  rw [taken_run] at run
  have pair : taken = (n,s) := by simpa using run
  have here : b = b' := by rw [← same]; exact congrArg (fun p => BaldStageCommand.parts p.2) pair
  rw [← here] at h
  have items := h.inputs.items
  rw [closed,show t.lib = false from CommandInputs.outside h.inputs closed] at items
  obtain ⟨_,rest,n,_,shut,none_,_⟩ := items
  have whole : Whole u.job := ⟨eq_of_beq magic,List.isEmpty_iff.mp starts⟩
  refine ⟨t,own,_,h,?_,agrees h plain whole job (CommandOpens.closed_inputs shut).1 opens informed (eq_of_beq x86),needs,entry⟩
  have := whole.1
  rw [job,loose_eq h.more.flavor] at this
  exact this

/-! ## The last steps -/

theorem ready : CommandEnd.Ready state b where
  simple := {
    gnu := ⟨_,rfl⟩, thumb := rfl, power := rfl, metal := rfl, fragment := rfl, exprs := rfl, ordered := rfl, aliases := rfl, format := rfl
    sections := rfl, replaces := rfl, called := rfl, startup := rfl, events := rfl }
  targets := rfl
  kept := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  z := rfl
  reports := rfl
  undefined := rfl
  values := rfl
  explicit := by decide +kernel
  build := rfl
  mode := rfl
  soname := rfl
  entry := rfl
  init := rfl
  paths := rfl
  base := rfl
  fatal := rfl
  hidden := rfl

/-- **`CommandEnd.end_agrees` for this command**: the options that `finish` returns are those of the Lean linker. -/
theorem ends : ∃ (o : bald_args_finish.Finished (σ := Unit)) (own : SystemLink.Options) (f : LinkFinish.Options) (now : Settings),
    bald_args_finish.finish rest state ⟨true,true,false⟩ () = ok (.Ok o,()) ∧
    CommandHanded.told ⟨o.common,o.elf⟩ b.dynamic.args.dynamic_data = ok now ∧ now.Agrees own f := by
  obtain ⟨t,own,f,h,magic,same,_,entry⟩ := carried
  obtain ⟨o,is⟩ : ∃ o, out = (.Ok o,()) := ⟨_,rfl⟩
  have run := out_run
  rw [is] at run
  obtain ⟨now,tells,agree⟩ := CommandEnd.end_agrees h magic rfl ready (g := ⟨true,true,false⟩) rfl rfl run same fun _ => entry
  exact ⟨o,own,f,now,run,tells,agree⟩

/-- The numbers of `--defsym` are in one list after `settle`. -/
theorem numbers_example : state.elf_dynamic.args.defsyms.val.map (fun d => (d.1.toUTF8.data.toList.map UInt8.toNat,d.2.val)) = [([120],5)] := by
  have all : ∀ xs, IteratorStream.Reads requests.next xs xs := by
    intro xs
    induction xs with
    | nil => exact .nil (j := []) rfl
    | cons x xs ih => exact .cons rfl ih
  obtain ⟨o,is⟩ : ∃ o, settled = (.Ok o,(),settled.2.2.1,settled.2.2.2) := ⟨_,rfl⟩
  have run := settled_run
  rw [is] at run
  have same := CommandSettle.defined (b := b) (all _) rfl run
  exact same.trans (by decide +kernel)

/-- What `build_elf_args` makes of the state. -/
theorem builds_example : ∃ (t : State) (elf : bald_args_elf.ElfArgs (σ := Unit)), Carries t b ∧
    bald_args_build_elf.build_elf_args ⟨none,false,b.layout,b.link,b.dynamic,state.diagnostics,state.script,b.optimization⟩ (.Shared,false)
      none 0#u64 (false,false) false false = ok (.Ok elf) ∧ elf.layout.gc_sections = t.job.gc := by
  obtain ⟨t,_,_,h,_⟩ := carried
  obtain ⟨elf,run,_,gc,_⟩ := BaldStageCommand.builds h ⟨none,false,b.layout,b.link,b.dynamic,state.diagnostics,state.script,b.optimization⟩
    ⟨rfl,rfl,rfl,rfl⟩ .Shared false _ _ _ false false
  exact ⟨t,elf,h,run,gc⟩

/-! ## A static program -/

def static_line : Slice Str := .from [toStr "-static",toStr "-o",toStr "a",toStr "a.o"] (by simp; scalar_tac)

run_def static_taken : bald_args_plain.words.start first before static_line

run_def static_out : bald_args_finish.finish rest static_taken.2 ⟨true,true,false⟩ ()

run_def static_says : match static_out.1 with
  | .Ok o => bald_args_output_mode.static_output (σ := Unit) ⟨o.common,o.elf⟩
  | .Err _ => ok false

run_def static_shared : bald_args_output_mode.OutputMode.shared static_taken.2.common.mode

def static_words : List String := ["-static","-o","a","a.o"]

/-- Libraries are archives, for both programs. -/
theorem archives_example : ∃ (t : State) (o : bald_args_finish.Finished (σ := Unit)),
    Carries t (BaldStageCommand.parts static_taken.2) ∧ static_out = (.Ok o,()) ∧
    bald_args_output_mode.static_output ⟨o.common,o.elf⟩ = ok true ∧ CommandPlain.fixed t = true := by
  have texts : List.Forall₂ Text static_line.val static_words := by
    rw [static_line,Slice.from_val]
    repeat first | exact .nil | refine .cons (OwnedText.owned _ _) ?_
  obtain ⟨ws,spelled⟩ : ∃ ws, CommandSpelled.spell static_words = some ws ∧ (Command.parse Command.defaults ws).toOption.isSome = true := by
    refine ⟨static_words,?_,?_⟩ <;> decide +kernel
  obtain ⟨t,parsed⟩ : ∃ t, Command.parse Command.defaults ws = .ok t := by
    have := spelled.2
    cases e : Command.parse Command.defaults ws with
    | ok t => exact ⟨t,rfl⟩
    | error _ => rw [e] at this; cases this
  have spelled := CommandSpelled.of_spell spelled.1
  have small : (static_words.map fun w => 2 + w.utf8ByteSize).sum ≤ 2^16 := by decide +kernel
  have short := CommandClaim.spelled_short spelled (by simp only [static_words]; scalar_tac) (small.trans (by scalar_tac))
  obtain ⟨b',⟨n,s,run,_,same⟩,h,_⟩ := BaldStageCommand.command spelled texts parsed short started
  rw [static_taken_run] at run
  have pair : static_taken = (n,s) := by simpa using run
  have here : BaldStageCommand.parts static_taken.2 = b' := by rw [← same]; exact congrArg (fun p => BaldStageCommand.parts p.2) pair
  rw [← here] at h
  obtain ⟨o,is⟩ : ∃ o, static_out = (.Ok o,()) := ⟨_,rfl⟩
  have static : bald_args_output_mode.static_output ⟨o.common,o.elf⟩ = ok true := by
    have run := static_says_run
    rw [is] at run
    exact run
  refine ⟨t,o,h,is,static,BaldStageCommand.archives h (args := ⟨o.common,o.elf⟩) ?_ static ?_ ?_ ?_⟩
  · refine static_shared_run.trans ?_; cases is; rfl
  · cases is; rfl
  · rw [← h.loader.2.1]
    have run : (match static_out.1 with
        | .Ok o => o.elf.layout.dynamic_linker_long == static_taken.2.elf_layout.args.dynamic_linker_long
        | .Err _ => false) = true := by decide +kernel
    rw [is] at run
    exact eq_of_beq run
  · -- The parser starts with the usual loader, which no option took away.
    intro off
    have own := h.loader.2.2
    rw [off,ite_eq_right Bool.false_ne_true] at own
    have some_ : (BaldStageCommand.parts static_taken.2).layout.args.dynamic_linker ≠ "" := by decide +kernel
    exact absurd own some_

/-! ## The claim -/

theorem simple_words : (match reading with
    | .ok s => s.job.loading.definitions.all (·.target.isNone) && !s.job.given.contains "--compress-debug-sections=zstd"
    | .error _ => false) = true := by decide +kernel

/-- **`CommandComplete.settings_claim` for the command of `CommandWitness`.** -/
theorem claim_example : ∃ (d : CommandClaim.Driver Unit) (own : SystemLink.Options) (f : LinkFinish.Options) (s : Settings),
    Settings.Asked disk command own f ∧ CommandAsked.read d disk command = some s ∧ s.Agrees own f := by
  obtain ⟨d⟩ := CommandDriver.driver_possible
  obtain ⟨own,f,asks,sized,paged,handled⟩ := hypotheses
  obtain ⟨s,run,_⟩ := options_claim d asks sized paged handled
  have simple : CommandComplete.Simple disk command := by
    intro j hands
    obtain ⟨_,_,read,_,_,_,_⟩ := hands
    have good := simple_words
    simp only [show reading = .ok _ from read,Bool.and_eq_true,Bool.not_eq_true'] at good
    refine ⟨fun d m => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp good.1 d m),fun m => ?_⟩
    have := good.2
    rw [List.contains_iff_mem.mpr m] at this
    cases this
  exact ⟨d,own,f,s,asks,run,(CommandComplete.settings_claim d).sound disk command own f s ⟨sized,paged,simple⟩ asks run⟩

#print axioms carried
#print axioms ends
#print axioms numbers_example
#print axioms builds_example
#print axioms archives_example
#print axioms claim_example
end CommandExample
