import CommandGathered
import LinkReferenceNoted
import BaldStages
import LibraryDirs
import SysrootMarker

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
  /-- Bald puts the directory `base` of `--sysroot` in front of a directory of the command as `bald_input_selection::sysroot_marker` says,
  which makes `own` out of `named`. After the directories `own`, Bald searches its usual ones, whose names are `system`, or none
  after `-nostdlib`. They are below `base` too. Then come the directories `more` of the scripts so far.
  `bald_input_selection::directory` gives the order. No file is larger than the memory. -/
  search : ∀ files, Fits files → ∀ (base : String) (named own system : List String), List.Forall₂ (SysrootMarker.Placed base) named own →
    (system = [] ∨ ∃ a, bald_input_selection.x86_64_dirs = ok a ∧ List.Forall₂ LibraryReference.Bytes a.val system) →
    ∀ more dirs, LibraryDirs.Listed own (system.map (base ++ ·)) more dirs → Search files dirs
  /-- Its reader of library scripts, for a command with the directories `start`. -/
  scripts : ∀ files base closed start, Scripts files base closed start

/-- The usual directories, unless the command has `-nostdlib`. -/
def usual (b : CommandOptions.Bald σ) : List String :=
  if b.common.information.no_standard_libraries then [] else (Command.standardDirs .x86).map (rooted "")

theorem rooted_mark (base p : String) : rooted base ("=" ++ p) = base ++ p := by
  have cut : ("=" ++ p).dropPrefix? "=" ≠ none := by
    rw [← String.dropPrefix?_toSlice,ne_eq,String.Slice.dropPrefix?_eq_none_iff,String.startsWith_toSlice,Bool.not_eq_false]
    exact String.startsWith_string_iff.mpr ⟨p.toList,by simp⟩
  unfold rooted
  cases h : ("=" ++ p).dropPrefix? "=" with
  | none => exact (cut h).elim
  | some r =>
    have whole := String.eq_append_of_dropPrefix?_string_eq_some h
    have : r.copy = p := by
      have := congrArg String.toList whole
      apply String.toList_inj.mp
      simpa using this.symm
    simp only
    exact congrArg (base ++ ·) this

theorem searches {b : CommandOptions.Bald σ} {own : List String} (x86 : wanted b = .x86) :
    searched b own = own.map (rooted (root b)) ++ (usual b).map (root b ++ ·) := by
  unfold BaldStageCommand.searched usual
  rw [x86,List.map_append]
  split
  · rfl
  · congr 1
    unfold Command.standardDirs
    simp only [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply,rooted_mark]
    simp

/-- Bald's search, in the directories of the reference. -/
def Driver.look (d : Driver σ) {files : Files} (fits : Fits files) (b : CommandOptions.Bald σ) (own : List String) : Searches files where
  base := root b
  closed := b.common.information.no_standard_libraries
  start := own.map (rooted (root b)) ++ (usual b).map (root b ++ ·)
  scripts := d.scripts files _ _ _
  of more := d.search files fits (root b) own _ _ (by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun p _ => SysrootMarker.placed _ p) (by
    unfold usual
    split
    · exact .inl rfl
    · exact .inr LibraryDirs.system_dirs) more _ (LibraryDirs.directory_order _ _ more)

/-- `words::start` takes this command from the first state to `b`. The search directories are `dirs`. -/
structure Took (d : Driver σ) (files : Files) (args : List String) (b : CommandOptions.Bald σ) (dirs : List String) : Prop where
  read : ∃ raw rust, (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw ∧
    List.Forall₂ Text rust.val raw ∧ ReadAll rust d.first d.before b
  dirs : List.Forall₂ CommandOptions.Path b.input.lib_dirs.val dirs

/-- Bald opens these files for the inputs. -/
def Found (d : Driver σ) (files : Files) (b : CommandOptions.Bald σ) (dirs : List String) (gs : List Got) : Prop :=
  ∃ (fits : Fits files) (after : _), Chain (Opened (d.look fits b dirs)) [] b.input.inputs.val gs after

/-- Bald reads the options `p.1` and the inputs `p.2`. -/
def Runs (d : Driver σ) (files : Files) (args : List String) (p : Settings × List (Sequence.Tree Given)) : Prop :=
  ∃ b dirs gs, Took d files args b dirs ∧ Found d files b dirs gs ∧ tree (b.input.inputs.val.zip gs) = .ok p.2 ∧
    p.1 = settings b args

open Classical in
/-- Stage 90 of Bald. -/
noncomputable def arguments (d : Driver σ) (files : Files) (args : List String) : Option (Settings × List (Sequence.Tree Given)) :=
  if h : ∃ p, Runs d files args p then some h.choose else none

/-- The commands that the theorems cover: all words are options that they know. This should become true for all commands of `Asks`. -/
def Handled (files : Files) (args : List String) : Prop :=
  ∀ raw, (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw → ∃ words, CommandSpelled.Spelled raw words

theorem spelled_length {raw words : List String} (h : CommandSpelled.Spelled raw words) : words.length ≤ 2 * raw.length := by
  induction h with
  | nil => simp
  | _ => simp only [List.length_cons] at *; omega

/-- The words can hold no more names of archives than their text allows. -/
theorem spelled_names {raw words : List String} (h : CommandSpelled.Spelled raw words) :
    CommandTaken.weigh words ≤ (raw.map fun w => 2 + CommandArchives.parting w).sum := by
  open CommandArchives in
  have eq : parting "=" = 0 := by decide +kernel
  have dashed_ : ∀ r ∈ CommandTables.dashes, parting r.2 = 0 := by decide +kernel
  have short_ : ∀ w ∈ ["-y","-P","-F","-h","-f","-A"], parting ((CommandTables.aliases.lookup w).getD w) = 0 := by decide +kernel
  have aliased : ∀ r ∈ CommandTables.aliases, parting r.2 = 0 := by decide +kernel
  induction h with
  | nil => exact Nat.le_refl 0
  | last => exact Nat.zero_le _
  | dashed row _ _ ih =>
    have := dashed_ _ (CommandRead.lookup_mem row)
    simp only [List.map_cons,List.sum_cons] at *
    omega
  | joined row _ _ _ _ ih =>
    have := dashed_ _ (CommandRead.lookup_mem row)
    simp only [List.map_cons,List.sum_cons,parting_append] at *
    omega
  | tight kind _ _ _ _ _ _ ih =>
    have := short_ _ kind
    simp only [CommandTaken.weigh_cons,List.map_cons,List.sum_cons,parting_append] at *
    omega
  | joint row _ _ _ _ _ _ _ ih =>
    have := aliased _ (CommandRead.lookup_mem row)
    simp only [CommandTaken.weigh_cons,List.map_cons,List.sum_cons,parting_append] at *
    omega
  | _ =>
    simp only [CommandTaken.weigh_cons,List.map_cons,List.sum_cons,parting_append,eq,show parting "-m" = 0 by decide +kernel,
      show parting "--just-symbols" = 0 by decide +kernel] at *
    omega

/-- A command that fits into memory leaves room for its words and names. -/
theorem spelled_short {raw words : List String} (h : CommandSpelled.Spelled raw words) (many : 2 * raw.length ≤ U32.max)
    (size : (raw.map fun w => 2 + w.utf8ByteSize).sum ≤ Usize.max) :
    words.length ≤ U32.max ∧ CommandTaken.weigh words ≤ Usize.max := by
  refine ⟨(spelled_length h).trans many,(spelled_names h).trans (le_trans ?_ size)⟩
  clear h many size
  induction raw with
  | nil => exact Nat.le_refl 0
  | cons w raw ih =>
    have := CommandArchives.parting_size w
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Each word fits, too. -/
theorem each_small {raw : List String} (size : (raw.map fun w => 2 + w.utf8ByteSize).sum ≤ Usize.max) :
    ∀ w ∈ raw, w.utf8ByteSize ≤ Usize.max := by
  induction raw with
  | nil => exact nofun
  | cons v raw ih =>
    simp only [List.map_cons,List.sum_cons] at size
    exact List.forall_mem_cons.mpr ⟨by omega,ih (by omega)⟩

/-- A word as Bald has it. -/
theorem word_text {w : String} (small : w.utf8ByteSize ≤ Usize.max) : ∃ a : Str, Text a w := by
  obtain ⟨a,bytes⟩ := ScriptGather.text_bytes small
  exact ⟨a,text_of_bytes bytes⟩

theorem command_texts {raw : List String} (many : raw.length ≤ Usize.max) (small : ∀ w ∈ raw, w.utf8ByteSize ≤ Usize.max) :
    ∃ rust : Slice Str, List.Forall₂ Text rust.val raw := by
  obtain ⟨xs,each⟩ : ∃ xs : List Str, List.Forall₂ Text xs raw := by
    clear many
    induction raw with
    | nil => exact ⟨[],.nil⟩
    | cons w raw ih =>
      obtain ⟨xs,each⟩ := ih fun w m => small w (by simp [m])
      obtain ⟨a,text⟩ := word_text (small w (by simp))
      exact ⟨a::xs,.cons text each⟩
  exact ⟨Slice.from xs (by rw [each.length_eq]; exact many),by rw [Slice.from_val]; exact each⟩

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
    (h : Runs d files args p) (k : Runs d files args q) : p = q := by
  obtain ⟨b,dirs,gs,took,found,made,same⟩ := h
  obtain ⟨b',dirs',gs',took',found',made',same'⟩ := k
  obtain ⟨rfl,rfl⟩ := took.unique took'
  obtain ⟨_,_,found⟩ := found
  obtain ⟨_,_,found'⟩ := found'
  cases all_unique found found'
  exact Prod.ext (same.trans same'.symm) (Except.ok.inj (made.symm.trans made'))

/-! ## The claim -/

/-- Bald reads a handled command as the reference does. -/
theorem runs (d : Driver σ) {files : Files} {args : List String} {x : LinkReference.Equivalence.Demand} (asks : LinkReference.Equivalence.Asks files args x)
    (sized : BaldStage.Sized files args) (handled : Handled files args) : ∃ p, Runs d files args p ∧ BaldStage.Arguments files args p.1 p.2 := by
  cases asks with
  | @intro raw s src script p r mode expanded _ accepted _ _ read flat prepared static _ _ =>
  obtain ⟨words,spelled⟩ := handled raw expanded
  obtain ⟨many,size,_⟩ := sized.command raw expanded
  have small := each_small size
  have short := spelled_short spelled many size
  obtain ⟨rust,texts⟩ := command_texts (by scalar_tac) small
  obtain ⟨b,x86,run,dirs,places,opened⟩ := opened_arguments expanded spelled texts accepted short d.start read flat
    (LinkReference.Equivalence.native prepared static)
  rw [places] at opened
  have took : Took d files args b s.job.dirs := ⟨⟨raw,rust,expanded,texts,run⟩,dirs⟩
  obtain ⟨⟨gs,after,found,exists_⟩,same⟩ := opened ⟨sized.disk,sized.scripts⟩ (d.look ⟨sized.disk,sized.scripts⟩ b s.job.dirs) (searches x86).symm rfl rfl
  obtain ⟨ts,made⟩ := exists_ (CommandGathered.prepared read prepared static)
  exact ⟨(settings b args,ts),⟨b,_,gs,took,⟨⟨sized.disk,sized.scripts⟩,after,found⟩,made,rfl⟩,same gs after ts found made⟩

/-- **`ArgumentsClaim` for the commands of `Handled`.** The next stages get the files and options
that the reference reads. -/
theorem claim (d : Driver σ) {files : Files} {args : List String} {x : LinkReference.Equivalence.Demand} (asks : LinkReference.Equivalence.Asks files args x)
    (sized : BaldStage.Sized files args) (handled : Handled files args) : ∃ p, arguments d files args = some p ∧ BaldStage.Arguments files args p.1 p.2 := by
  obtain ⟨p,run,good⟩ := runs d asks sized handled
  have some_ : ∃ p, Runs d files args p := ⟨p,run⟩
  refine ⟨p,?_,good⟩
  unfold arguments
  rw [dite_eq_left some_]
  exact congrArg some (some_.choose_spec.unique run)

/-- With this, `ArgumentsClaim` needs `Handled` for every command that both linkers know, which `CommandComplete.all_handled` proves. -/
theorem whole {ρ : Type} [bald_output_apply_types.Foreign ρ] (d : Driver σ) (s : BaldStage.Stages ρ) (shipped : s.arguments = arguments d)
    (all : ∀ files args x, BaldStage.Sized files args → LinkReference.Equivalence.Asks files args x → Handled files args) : BaldStage.ArgumentsClaim s where
  sound files args x y xs sized asks run := by
    obtain ⟨p,here,good⟩ := claim d asks sized (all files args x sized asks)
    rw [shipped,here] at run
    cases run
    exact good
  complete files args x sized asks _ := by
    obtain ⟨p,here,_⟩ := claim d asks sized (all files args x sized asks)
    rw [shipped,here]
    rfl

#print axioms claim
#print axioms whole
end CommandClaim
