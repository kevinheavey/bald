import CommandGathered
import BaldStages
import LibraryDirs

/-! Stage 90 as one function: the inputs and options that Bald reads from a command, and the claim
`ArgumentsClaim` for the commands that `Handled` allows. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.ScriptSource CommandWords CommandInputs CommandFiles CommandOpens
open CoreLink (Files Snapshot)
open bald_args
open BaldStage (Given Settings)
open BaldStageCommand (ReadAll root searched settings wanted)
namespace CommandClaim
variable {σ : Type} [bald_args.Foreign σ]

/-- What the driver supplies: the first state of the parser and the search for libraries. -/
structure Driver (σ : Type) [bald_args.Foreign σ] where
  first : bald_args_state.ParseState (σ := σ)
  before : bald_args_plain.words.Before (σ := σ)
  start : BaldStageCommand.First first before
  /-- After the directories `own` of the command, Bald searches its usual ones, whose names are `system`, or none
  after `-nostdlib`. -/
  search : ∀ files (own system : List String),
    (system = [] ∨ ∃ a, bald_input_selection.x86_64_dirs = ok a ∧ List.Forall₂ LibraryReference.Bytes a.val system) →
    Search files (own.map (rooted "") ++ system)

/-- The command is for x86-64 and has no other root directory. The usual directories depend on both. -/
def Ordinary (b : CommandOptions.Bald σ) : Prop :=
  root b = "" ∧ wanted b = .x86

/-- The usual directories, unless the command has `-nostdlib`. -/
def usual (b : CommandOptions.Bald σ) : List String :=
  if b.common.information.no_standard_libraries then [] else (Command.standardDirs .x86).map (rooted "")

theorem searches {b : CommandOptions.Bald σ} {own : List String} (h : Ordinary b) :
    searched b own = own.map (rooted "") ++ usual b := by
  unfold BaldStageCommand.searched usual
  rw [h.1,h.2,List.map_append]
  split <;> rfl

/-- Bald's search, in the directories of the reference. -/
def Driver.look (d : Driver σ) (files : Files) (b : CommandOptions.Bald σ) (own : List String) :
    Search files (own.map (rooted "") ++ usual b) :=
  d.search files own _ (by
    unfold usual
    split
    · exact .inl rfl
    · exact .inr LibraryDirs.system_dirs)

/-- `words::start` takes this command from the first state to `b`. The search directories are `dirs`. -/
structure Took (d : Driver σ) (files : Files) (args : List String) (b : CommandOptions.Bald σ) (dirs : List String) : Prop where
  read : ∃ raw rust, (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw ∧
    List.Forall₂ Text rust.val raw ∧ ReadAll rust d.first d.before b
  dirs : List.Forall₂ CommandOptions.Path b.input.lib_dirs.val dirs

/-- Bald opens these files for the inputs. -/
def Found (d : Driver σ) (files : Files) (b : CommandOptions.Bald σ) (dirs : List String) (gs : List Got) : Prop :=
  List.Forall₂ (Opened (d.look files b dirs)) b.input.inputs.val gs

/-- Bald reads the options `p.1` and the inputs `p.2`. -/
def Runs (d : Driver σ) (files : Files) (args : List String) (p : Settings × List (Sequence.Tree Given)) : Prop :=
  ∃ b dirs gs, Took d files args b dirs ∧ Found d files b dirs gs ∧ tree (b.input.inputs.val.zip gs) = .ok p.2 ∧
    p.1 = settings b args

open Classical in
/-- Stage 90 of Bald. -/
noncomputable def arguments (d : Driver σ) (files : Files) (args : List String) : Option (Settings × List (Sequence.Tree Given)) :=
  if h : ∃ p, Runs d files args p then some h.choose else none

/-- The commands that the theorems cover. This should become true for all commands of `Asks`. -/
structure Handled (d : Driver σ) (files : Files) (args : List String) : Prop where
  /-- Every word is covered, and the command fits into memory. -/
  words : ∀ raw, (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw →
    (∃ words, CommandSpelled.Spelled raw words ∧ words.length ≤ U32.max) ∧ ∃ rust : Slice Str, List.Forall₂ Text rust.val raw
  ordinary : ∀ b dirs, Took d files args b dirs → Ordinary b
  /-- Names of libraries are usual, and Bald's small reader accepts each library script. -/
  inputs : ∀ b dirs, Took d files args b dirs → ∀ i ∈ b.input.inputs.val, Usual i ∧ Readable (d.look files b dirs) i

/-! ## The driver has no choice -/

theorem byte_injective : Function.Injective (fun x : Std.U8 => x.val.toUInt8) := by
  intro x y h
  have back : ∀ z : Std.U8, z.val.toUInt8.toNat = z.val := fun z => Nat.mod_eq_of_lt (by scalar_tac)
  exact UScalar.eq_of_val_eq ((back x).symm.trans ((congrArg UInt8.toNat h).trans (back y)))

theorem text_unique {a b : Str} {w : String} (x : Text a w) (y : Text b w) : a = b :=
  Slice.eq_iff _ _ |>.mpr (List.map_injective_iff.mpr byte_injective (x.bytes.symm.trans y.bytes))

theorem word_unique {a : Str} {v w : String} (x : Text a v) (y : Text a w) : v = w := by
  have := x.symm.trans y
  simpa using this

theorem path_unique {p : List Std.U8} {v w : String} (x : CommandOptions.Path p v) (y : CommandOptions.Path p w) : v = w := by
  obtain ⟨a,x,e⟩ := x
  obtain ⟨b,y,e'⟩ := y
  cases Slice.eq_iff _ _ |>.mpr (e.symm.trans e')
  exact word_unique x y

theorem line_unique {xs ys : List Str} {ws : List String} (a : List.Forall₂ Text xs ws) (b : List.Forall₂ Text ys ws) : xs = ys :=
  forall_unique a.flip b.flip fun _ _ _ _ x y => text_unique x y

theorem read_unique {line : Slice Str} {s : bald_args_state.ParseState (σ := σ)} {w} {x y : CommandOptions.Bald σ}
    (h : ReadAll line s w x) (k : ReadAll line s w y) : x = y := by
  obtain ⟨_,_,h,_,rfl⟩ := h
  obtain ⟨_,_,k,_,rfl⟩ := k
  have e := h.symm.trans k
  simp only [ok.injEq,Prod.mk.injEq] at e
  rw [e.2]

theorem Took.unique {d : Driver σ} {files : Files} {args : List String} {b c : CommandOptions.Bald σ} {xs ys : List String}
    (h : Took d files args b xs) (k : Took d files args c ys) : b = c ∧ xs = ys := by
  obtain ⟨raw,rust,e,texts,run⟩ := h.read
  obtain ⟨raw',rust',e',texts',run'⟩ := k.read
  cases e.symm.trans e'
  cases Slice.eq_iff _ _ |>.mpr (line_unique texts texts')
  cases read_unique run run'
  exact ⟨rfl,forall_unique h.dirs k.dirs fun _ _ _ _ x y => path_unique x y⟩

theorem Runs.unique {d : Driver σ} {files : Files} {args : List String} {p q : Settings × List (Sequence.Tree Given)}
    (handled : Handled d files args) (h : Runs d files args p) (k : Runs d files args q) : p = q := by
  obtain ⟨b,dirs,gs,took,found,made,same⟩ := h
  obtain ⟨b',dirs',gs',took',found',made',same'⟩ := k
  obtain ⟨rfl,rfl⟩ := took.unique took'
  cases all_unique found found' fun i m => (handled.inputs _ _ took i m).1
  exact Prod.ext (same.trans same'.symm) (Except.ok.inj (made.symm.trans made'))

/-! ## The claim -/

/-- Bald reads a handled command as the reference does. -/
theorem runs (d : Driver σ) {files : Files} {args : List String} {x : LinkReference.Equivalence.Demand} (asks : LinkReference.Equivalence.Asks files args x)
    (handled : Handled d files args) : ∃ p, Runs d files args p ∧ BaldStage.Arguments files args p.1 p.2 := by
  cases asks with
  | @intro raw s src script p r mode expanded _ accepted _ _ read flat prepared static _ _ =>
  obtain ⟨⟨words,spelled,short⟩,rust,texts⟩ := handled.words raw expanded
  obtain ⟨b,run,dirs,places,opened⟩ := opened_arguments expanded spelled texts accepted short d.start read flat
  rw [places] at opened
  have took : Took d files args b s.job.dirs := ⟨⟨raw,rust,expanded,texts,run⟩,dirs⟩
  have ordinary := handled.ordinary b _ took
  rw [searches ordinary] at opened
  have all := handled.inputs b _ took
  obtain ⟨⟨gs,found,exists_⟩,same⟩ := opened (d.look files b s.job.dirs) ordinary.1 ordinary.2 (fun i m => (all i m).1) (fun i m => (all i m).2)
  obtain ⟨ts,made⟩ := exists_ (CommandGathered.prepared read prepared static)
  exact ⟨(settings b args,ts),⟨b,_,gs,took,found,made,rfl⟩,same gs ts found made⟩

/-- **`ArgumentsClaim` for the commands of `Handled`.** The next stages get the files and options
that the reference reads. -/
theorem claim (d : Driver σ) {files : Files} {args : List String} {x : LinkReference.Equivalence.Demand} (asks : LinkReference.Equivalence.Asks files args x)
    (handled : Handled d files args) : ∃ p, arguments d files args = some p ∧ BaldStage.Arguments files args p.1 p.2 := by
  obtain ⟨p,run,good⟩ := runs d asks handled
  have some_ : ∃ p, Runs d files args p := ⟨p,run⟩
  refine ⟨p,?_,good⟩
  unfold arguments
  rw [dite_eq_left some_]
  exact congrArg some (some_.choose_spec.unique handled run)

/-- What is left of stage 90 is `Handled` for every command that both linkers know. -/
theorem whole {ρ : Type} [bald_output_apply_types.Foreign ρ] (d : Driver σ) (s : BaldStage.Stages ρ) (shipped : s.arguments = arguments d)
    (all : ∀ files args x, LinkReference.Equivalence.Asks files args x → Handled d files args) : BaldStage.ArgumentsClaim s where
  sound files args x y xs asks run := by
    obtain ⟨p,here,good⟩ := claim d asks (all files args x asks)
    rw [shipped,here] at run
    cases run
    exact good
  complete files args x asks _ := by
    obtain ⟨p,here,_⟩ := claim d asks (all files args x asks)
    rw [shipped,here]
    rfl

#print axioms claim
#print axioms whole
end CommandClaim
