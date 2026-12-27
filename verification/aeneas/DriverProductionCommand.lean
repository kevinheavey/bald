import CommandComplete
import CommandHanded
import DriverStripParity
import Batteries.Tactic.OpenPrivate

/-! From the raw ld.bfd domain to the actual words::start call. Search,
resolution, and the existence of a successful link play no part here. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open Aeneas Aeneas.Std Result bald_args
open CoreLink (Files Snapshot)
open LinkReference.Command CommandOptions CommandWords
open DriverGnuDomain DriverStripParity
open private initial options suffix domain from DriverStripParity

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {disk : Files} {strip : Bool} {paths : List String}

/-- The state just before State.finish sets fixed. -/
def scanned (strip : Bool) (paths : List String) : State :=
  {state strip paths with job.fixed := false}

theorem rawParse (h : Domain disk (argv strip paths)) :
    parse defaults (argv strip paths) = .ok (scanned strip paths) := by
  rw [options,suffix strip paths (fun p hp => ((domain h).2.2 p hp).1),List.nil_append]
  rfl

theorem operands (h : Domain disk (argv strip paths)) :
    ∀ p ∈ paths, Direct disk p := (domain h).2.2

theorem firstLetter {p : String} (h : Direct disk p) :
    p.toList.head?.any Char.isAlphanum = true := by
  have hp := h.1
  simp only [path,Bool.and_eq_true] at hp
  exact hp.1.2

theorem bounds {args} (h : Domain disk args) :
    plugins args ∧ (∀ w ∈ args, w.utf8ByteSize ≤ 255) := by
  obtain ⟨s,ps,rfl,_,_,direct⟩ := h
  have each : ∀ w ∈ argv s ps, w.startsWith "-plugin-opt" = false ∧
      w.startsWith "--plugin-opt" = false ∧ w.utf8ByteSize ≤ 255 := by
    intro w mem
    rcases List.mem_append.mp mem with flag | file
    · have good : ∀ x ∈ (["-static"] ++ (if s then ["-s"] else []) ++ ["-z","noexecstack","-o","out"]),
          x.startsWith "-plugin-opt" = false ∧ x.startsWith "--plugin-opt" = false ∧ x.utf8ByteSize ≤ 255 := by
        cases s <;> decide +kernel
      exact good _ flag
    have first := firstLetter (direct w file)
    have small := (direct w file).1
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at small
    refine ⟨?_,?_,small.1.1.1⟩ <;> rw [String.startsWith_string_eq_false_iff] <;>
      rintro ⟨tail,e⟩ <;> rw [← e] at first <;> change false = true at first <;> contradiction
  refine ⟨fun w m bad => ?_,fun w m => (each w m).2.2⟩
  simp [(each w m).1,(each w m).2.1] at bad

theorem room {args} (h : Domain disk args) :
    2 * args.length ≤ U32.max ∧ (args.map fun w => 2 + w.utf8ByteSize).sum ≤ Usize.max := by
  have small (xs : List String) (fit : ∀ w ∈ xs, w.utf8ByteSize ≤ 255) :
      (xs.map fun w => 2 + w.utf8ByteSize).sum ≤ 257 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := fit x List.mem_cons_self
      have := ih (fun y m => fit y (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := bounded h
  have := small args (bounds h).2
  constructor <;> scalar_tac

variable {σ : Type} [Foreign σ]

/-- Arbitrary UTF-8 slice representing these words, arbitrary successful
translated default constructor and quiet GNU startup. -/
theorem consume (h : Domain disk (argv strip paths)) {line : Slice Str}
    (texts : List.Forall₂ Text line.val (argv strip paths))
    {s : bald_args_state.ParseState (σ := σ)} {w} (start : BaldStageCommand.First s w) :
    ∃ b, BaldStageCommand.ReadAll line s w b ∧ Carries (scanned strip paths) b := by
  have plain : CommandComplete.Plain (scanned strip paths) := by
    constructor
    · change ∀ o ∈ history strip, o ∉ unshared
      cases strip <;> decide +kernel
    · change ∀ d ∈ ([] : List _), _
      simp
    · change "--compress-debug-sections=zstd" ∉ history strip
      cases strip <;> decide +kernel
  obtain ⟨gcc,tiny⟩ := bounds h
  obtain ⟨many,size⟩ := room h
  have raw := rawParse h
  obtain ⟨words,spell⟩ := CommandComplete.complete raw plain (by decide) gcc
    (fun x m => by change x.utf8ByteSize + 64 < _; have := tiny x m; omega)
  rw [CommandSpelled.same_line spell] at raw
  obtain ⟨b,run,kept,_⟩ := BaldStageCommand.command spell texts raw
    (CommandClaim.spelled_short spell many size) start
  exact ⟨b,run,kept⟩

/-- The extra policy fields are read from the very state used for
BaldStage.Settings. They are absent from that smaller static record. -/
structure Policy (x : SystemLink.Stages.Settings) : Prop where
  executable : x.kind = .exec
  duplicates : x.multiple = false
  objects : x.checksObjects = true
  libraries : x.checksLibraries = true
  gc : x.gc = false
  buildId : x.buildId = none
  ignored : x.ignored = []
  stack : x.stackCode ≠ some true

theorem policy {b : Bald σ} (c : Carries (scanned strip paths) b) :
    Policy (CommandAsked.asked b) := by
  have mode : CommandAsked.isShared b.common.mode = false ∧ (CommandAsked.asked b).kind = .exec := by
    rcases CommandAsked.kinds c with ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨a,k,_⟩
    · cases bad
    · cases bad
    · exact ⟨a,k⟩
  refine ⟨mode.2,?_,?_,?_,c.gc,?_,?_,?_⟩
  · simp only [CommandAsked.asked,c.more.multiple,← c.more.quiet]
    rfl
  · rw [CommandAsked.objects_same c,mode.1]; rfl
  · rw [CommandAsked.libraries_same c,mode.1]; rfl
  · have id : identity b.layout.build_id = none := congrArg LinkFinish.Options.buildId c.finish.symm
    simp only [CommandAsked.asked,id,Option.map_none]
  · simp only [CommandAsked.asked,← c.more.overlooked]; rfl
  · intro yes
    have bad : false = true := c.switches.2.2.2.mp yes
    contradiction

/-- All fields of the existing static stage record, including the strip
choice, default entry, and the original unexpanded command. -/
def projected (strip : Bool) (paths : List String) : BaldStage.Settings where
  entry := LinkReserved.ascii "_start"
  forced := []
  defined := []
  gc := false
  index := false
  finish := (state strip paths).job.finish
  words := argv strip paths

theorem projection {b : Bald σ} (c : Carries (scanned strip paths) b) :
    BaldStageCommand.settings b (argv strip paths) = projected strip paths := by
  have entry : b.common.args.entry = .DriverDefault := c.entry
  have forced : b.dynamic.args.undefined.val = [] := List.eq_nil_of_length_eq_zero c.forced.length_eq
  unfold BaldStageCommand.settings
  rw [entry,forced,← c.more.assigned,c.gc,c.header,← c.finish]
  rfl

theorem read (d : CommandClaim.Driver σ) (h : Domain disk (argv strip paths)) :
    ∃ b, CommandClaim.Took d disk (argv strip paths) b [] ∧ Carries (scanned strip paths) b ∧
      CommandAsked.read d disk (argv strip paths) = some (CommandAsked.asked b) ∧
      Policy (CommandAsked.asked b) ∧ BaldStageCommand.settings b (argv strip paths) = projected strip paths := by
  obtain ⟨many,size⟩ := room h
  obtain ⟨line,texts⟩ := CommandClaim.command_texts (by scalar_tac) (CommandClaim.each_small size)
  obtain ⟨b,run,c⟩ := consume h texts d.start
  have expanded := congrArg (fun x : Snapshot (List String) => x.run disk) (expandPlain .gnu 15 (responseFree h))
  have seen : CommandAsked.Read d disk (argv strip paths) (CommandAsked.asked b) := ⟨_,line,b,expanded,texts,run,rfl⟩
  refine ⟨b,⟨⟨_,line,expanded,texts,run⟩,c.dirs⟩,c,?_,policy c,projection c⟩
  have exists_ : ∃ x, CommandAsked.Read d disk (argv strip paths) x := ⟨_,seen⟩
  rw [CommandAsked.read,dite_eq_left exists_]
  exact congrArg some (exists_.choose_spec.unique seen)

#print axioms rawParse
#print axioms operands
#print axioms firstLetter
#print axioms bounds
#print axioms room
#print axioms consume
#print axioms policy
#print axioms projection
#print axioms read
end LinkReference.Equivalence.DriverProductionCommand
