import DriverAfterOptionsWords
import DriverProductionCommandScript

/-! Preserve the default error slots, version flags and active-token
accounting on both direct argv shapes, including all positional files. -/
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Command CommandWords CommandTaken CommandInputs CommandOptions BaldStageCommand
namespace LinkReference.Equivalence.DriverAfterOptions
open DriverGnuDomain DriverProductionCommand
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {σ : Type} [Foreign σ] {b : Bald σ} {disk : CoreLink.Files}

private theorem files {args : List Str} {paths : List String} {s : State}
    (texts : List.Forall₂ Text args paths) (direct : ∀ p ∈ paths, Direct disk p)
    (inputs : Inputs s b.input b.stack) (room : Room b.input b.stack paths.length)
    (frame : QuietTail b) : ∃ u, Reads args b u ∧ QuietTail u := by
  induction texts generalizing s b with
  | nil => exact ⟨b,.nil,frame⟩
  | @cons a p rest ps text _ ih =>
    have first := firstLetter (direct p List.mem_cons_self)
    have file : isFile p = true := by
      have dash : p.startsWith "-" = false := by
        rw [String.startsWith_string_eq_false_iff]
        rintro ⟨xs,e⟩
        rw [← e] at first
        change false = true at first
        contradiction
      simp [isFile,dash]
    obtain ⟨x,v,made,pushed,next,less⟩ := push_ok' inputs room true (.file text file)
    let b' := {b with input.inputs := v}
    obtain ⟨u,run,tail⟩ := ih (b := b') (fun w m => direct w (List.mem_cons_of_mem _ m))
      next less ⟨frame.tokens,frame.consumed,frame.dirs,frame.error,frame.deferred,frame.version,
        frame.named,frame.short,frame.dot⟩
    refine ⟨u,reads_one (word_file (i := {b.input with inputs := v}) (file_word text file) ?_) run,tail⟩
    simp [bald_args_state.InputState.push_file,show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,
      made,pushed]

private theorem literal {w : String} {ws : List String} {args : List Str}
    (texts : List.Forall₂ Text args (w::ws)) (small : w.toByteArray.size ≤ 64) :
    ∃ rest, List.Forall₂ Text rest ws ∧ args = lit w :: rest := by
  obtain ⟨a,rest,text,tail,rfl⟩ := List.forall₂_cons_right_iff.mp texts
  exact ⟨rest,tail,by rw [CommandTaken.known small text]⟩

private theorem rest {args : List Str} {paths : List String} {s : State}
    (texts : List.Forall₂ Text args (["-z","noexecstack","-o","out"] ++ paths))
    (direct : ∀ p ∈ paths, Direct disk p) (inputs : Inputs s b.input b.stack)
    (room : Room b.input b.stack paths.length) (frame : QuietTail b)
    (mode : b.common.mode = .Gnu (.Executable false)) (ld64 : b.macho.ld64_syntax = false)
    (out : b.macho.output_option = none) : ∃ u, Reads args b u ∧ QuietTail u := by
  obtain ⟨_,keys,rfl⟩ := literal texts (by decide +kernel)
  obtain ⟨_,opts,rfl⟩ := literal keys (by decide +kernel)
  obtain ⟨_,value,rfl⟩ := literal opts (by decide +kernel)
  obtain ⟨_,tail,rfl⟩ := literal value (by decide +kernel)
  obtain ⟨link,readZ⟩ := stackStep b
  let b' := {b with link}
  obtain ⟨u,run,kept⟩ := files (b := outputWord b' (lit "out")) tail direct inputs room
    ⟨frame.tokens,frame.consumed,frame.dirs,frame.error,frame.deferred,frame.version,
      frame.named,frame.short,frame.dot⟩
  exact ⟨u,reads_two readZ (reads_two (outputStep (b := b') mode ld64 out inputs.argv _) run),kept⟩

variable {s : bald_args_state.ParseState (σ := σ)} {w : bald_args_plain.words.Before (σ := σ)}
  {strip : Bool} {paths : List String}

theorem readFrame (h : Domain disk (argv strip paths)) {args : List Str}
    (texts : List.Forall₂ Text args (argv strip paths)) (first : First s w)
    (frame : QuietTail (ready s w)) :
    ∃ u, Reads args (ready s w) u ∧ QuietTail u := by
  have few : paths.length ≤ U32.max := by
    have small := bounded h
    simp only [argv,List.length_append] at small
    rw [U32.max_eq]
    omega
  obtain ⟨c,r⟩ := BaldStageCommand.starts (m := 0) first ⟨few,Nat.zero_le _⟩
  let b := staticWord (ready s w)
  have ins : Inputs {defaults with flags.static := true} b.input b.stack :=
    ⟨c.inputs.argv,by simp [b,staticWord,c.inputs.settings],c.inputs.plain,c.inputs.saved,
     c.inputs.coff,c.inputs.lib,c.inputs.matched,c.inputs.depth,c.inputs.items⟩
  have room : Room b.input b.stack paths.length :=
    ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩
  have quiet : QuietTail b := ⟨frame.tokens,frame.consumed,frame.dirs,frame.error,
    frame.deferred,frame.version,frame.named,frame.short,frame.dot⟩
  have mode : b.common.mode = .Gnu (.Executable false) := rfl
  have ld64 : b.macho.ld64_syntax = false := c.elf.1
  have out : b.macho.output_option = none := c.elf.2.1
  have step := staticStep (b := ready s w) rfl c.elf.1 c.elf.2.1
  have direct := DriverProductionCommand.operands h
  cases strip
  · obtain ⟨_,tail,rfl⟩ := literal texts (by decide +kernel)
    obtain ⟨u,run,done⟩ := rest tail direct ins room quiet mode ld64 out
    exact ⟨u,reads_one (step _) run,done⟩
  · obtain ⟨_,more,rfl⟩ := literal texts (by decide +kernel)
    obtain ⟨_,tail,rfl⟩ := literal more (by decide +kernel)
    obtain ⟨u,run,done⟩ := rest (b := stripWord b) tail direct ins room
      ⟨quiet.tokens,quiet.consumed,quiet.dirs,quiet.error,quiet.deferred,quiet.version,
        quiet.named,quiet.short,quiet.dot⟩ mode ld64 out
    exact ⟨u,reads_one (step _) (reads_one (stripStep mode ld64 _) run),done⟩

/-- An inactive token parser alone would not imply successful finish.
Use the empty tokens and zero consumption of invoke's Before. -/
def before (σ : Type) [Foreign σ] : bald_args_plain.words.Before (σ := σ) :=
  ⟨none,none,none,⟨false,alloc.vec.Vec.new _,0#usize⟩,alloc.vec.Vec.new _,false,true⟩

theorem initial (first : First s (before σ)) : QuietTail (ready s (before σ)) := by
  have d := first.parts
  have i := d.input
  have c := d.common
  have l := d.layout
  have o := d.optimization
  unfold bald_args_state.InputState.Insts.CoreDefaultDefault.default at i
  iterate 5 obtain ⟨_,_,i⟩ := CommandSteps.bound i
  obtain ⟨_,dirs,i⟩ := CommandSteps.bound i
  have input := CommandSteps.of_ok i
  simp only [core.option.Option.Insts.CoreDefaultDefault.default,ok.injEq] at dirs
  unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at c
  iterate 7 obtain ⟨_,_,c⟩ := CommandSteps.bound c
  have common := CommandSteps.of_ok c
  unfold bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default at o
  iterate 2 obtain ⟨_,_,o⟩ := CommandSteps.bound o
  have optimization := CommandSteps.of_ok o
  unfold bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default at l
  obtain ⟨_,_,l⟩ := CommandSteps.bound l
  obtain ⟨_,args,l⟩ := CommandSteps.bound l
  obtain ⟨_,_,l⟩ := CommandSteps.bound l
  obtain ⟨_,slots,l⟩ := CommandSteps.bound l
  have layout := CommandSteps.of_ok l
  unfold bald_args_elf.LayoutArgs.Insts.CoreDefaultDefault.default at args
  iterate 16 obtain ⟨_,_,args⟩ := CommandSteps.bound args
  obtain ⟨_,control,args⟩ := CommandSteps.bound args
  obtain ⟨_,_,args⟩ := CommandSteps.bound args
  have options := CommandSteps.of_ok args
  simp [core.default.DefaultArray.default,core.option.Option.Insts.CoreDefaultDefault.default] at slots
  simp [bald_layout_control.LayoutControl.Insts.CoreDefaultDefault.default,core.default.DefaultArray.default,
    core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default] at control
  dsimp only [parts] at input common optimization layout
  constructor
  · rfl
  · rfl
  · simp only [← input,← dirs]
  · simp only [← optimization]
  · simp only [← common]
  · simp only [← common]
  · simp only [← layout]
  · simp only [← layout,← slots]
    rfl
  · simp only [← layout,← options,← control]

theorem readQuiet (h : Domain disk (argv strip paths))
    (fresh : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s)
    {line : Slice Str} (texts : List.Forall₂ Text line.val (argv strip paths))
    {n : Usize} {t} (run : invoke s line = ok (n,t)) :
    n.val = line.val.length ∧ Carries (scanned strip paths) (parts t) ∧ QuietTail (parts t) := by
  have first : First s (before σ) := ⟨fresh,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨_,⟨_,_,eq,all,rfl⟩,c⟩ := consume h texts first
  obtain ⟨u,reads,kept⟩ := readFrame h texts first (initial first)
  obtain ⟨k,len,loop⟩ := reads_loop reads line 0#usize rfl (Nat.zero_le _)
  have success : WordsRead line (ready s (before σ)) u := by
    refine ⟨k,len,?_⟩
    unfold bald_args_plain.words.read bald_args_plain.words.read_line
    exact after_ok loop rfl
  obtain ⟨_,_,other,_,rfl⟩ := BaldStageCommand.read_all first.quiet success
  simp only [invoke,(selected h).2,bind_ok] at run
  change bald_args_plain.words.start s (before σ) line = ok (n,t) at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (CommandSteps.of_ok (eq.symm.trans run))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (CommandSteps.of_ok (other.symm.trans run))
  exact ⟨all,c,kept⟩

#print axioms readFrame
#print axioms initial
#print axioms readQuiet
end LinkReference.Equivalence.DriverAfterOptions
