import DriverFirstPostLeaves
import DriverCommandRootReader
import CommandDriver
import DriverGnuDomainExamples

/-! Use the parser state supplied by First. CommandClaim.Driver also
needs searches and library scripts. Their existing existence proofs
are independent of the state. No claim about Rust filesystem effects. -/
namespace LinkReference.Equivalence.DriverFrontRoot
open Aeneas Aeneas.Std Result bald_args
open DriverPositiveExample
open DriverGnuDomain DriverProductionCommand
open DriverAfterOptions (before)
open DriverParsedState (FrontCalls Ops resumed)
open DriverOptionsFinish (PS Roots written)
open BaldStageCommand (First parts settings)
open DriverCommandRoot (command quiet)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev names := ["a.o","b.o"]

/-- The bound is for every readable path on this disk. -/
theorem fits : CommandFiles.Fits PC.files := by
  have known (p : String) (b : ByteArray) (found : PC.files.read p = some b) :
      p.utf8ByteSize ≤ 4096 ∧ b.size ≤ 1048576 := by
    have mem : p ∈ names := by
      simp only [PC.files] at found
      split at found
      · rename_i eq
        simp [eq,names]
      split at found
      · rename_i eq
        simp [eq,names]
      cases found
    obtain ⟨b',len,_,same,_⟩ := (operands (strip := true) (paths := names) pc p mem).openFile
    have equal : b = b' := Option.some.inj (found.symm.trans same)
    subst b'
    refine ⟨?_,len⟩
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide +kernel
  constructor
  · intro p b found
    obtain ⟨size,len⟩ := known p b found
    exact ⟨size,by scalar_tac⟩
  · intro p src found _
    exact (known _ _ found).2

variable {σ : Type} [Foreign σ] {s t : PS σ} {n : Usize}
  {strip : Bool} {line : Slice Str}

noncomputable def driver (first : First s (before σ)) : CommandClaim.Driver σ where
  first := s
  before := before σ
  start := first
  search := fun _ fit _ _ _ _ _ _ _ dirs _ => (CommandDriver.search_possible fit dirs).some
  scripts := fun files base closed start => (CommandFiles.scripts_possible files base closed start).some

/-- Align the root reader by equality of the full translated result,
including the count and all fields outside parts. -/
structure Read (first : First s (before σ)) (strip : Bool) (line : Slice Str)
    (n : Usize) (t : PS σ) : Prop where
  ran : bald_args_plain.words.start s (before σ) line = ok (n,t)
  observed : DriverFirstState.Returns (DriverFirstState.leaves s)
  retained : DriverFirstState.leaves t = DriverFirstState.leaves s
  finalLeaves : DriverFirstState.leaves (written (resumed t)) = DriverFirstState.leaves s
  took : CommandClaim.Took (quiet (driver first)) PC.files (argv strip names) (parts t) []
  asked : CommandAsked.read (quiet (driver first)) PC.files (argv strip names) =
    some (CommandAsked.asked (parts (written (resumed t))))
  arguments : CommandClaim.arguments (quiet (driver first)) PC.files (argv strip names) =
    some (settings (parts (written (resumed t))) (argv strip names),leavesOf PC.files names)
  projection : settings (parts (written (resumed t))) (argv strip names) = projected strip names
  root : command (quiet (driver first)) PC.files (argv strip names) =
    some (settings (parts (written (resumed t))) (argv strip names),names)
  delivered : ∀ {δ : Type} (front : FrontCalls σ) (ops : Ops) (loaded : UInt8) (roots : Roots)
    (error : PS σ → Bool → Bool → Str → δ),
    DriverPostOptions.Delivered front ops loaded roots error strip names line s n t
      (written (resumed t))

theorem fromStart (first : First s (before σ)) (h : Domain PC.files (argv strip names))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip names))
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t)) :
    Read first strip line n t := by
  -- Instantiate the root reader once to recover its command witness.
  -- Delivery below quantifies over every interpretation of the callbacks.
  let front : FrontCalls σ := ⟨fun _ _ _ _ => none,fun _ _ => none⟩
  let ops : Ops := ⟨fun h _ => h,fun v _ => v,fun _ _ => ([],.error "unexpected metadata")⟩
  let roots : Roots := ⟨fun _ _ => false,fun _ => none⟩
  obtain ⟨k,u,sent,took,asked,_,opened,cmd⟩ :=
    DriverCommandRoot.reader (driver first) front ops 0 roots (fun _ _ _ x => x) fits h texts
  have eq := sent.read.symm.trans ran
  rw [ok.injEq] at eq
  cases eq
  have same := DriverFirstPost.retained h first texts ran
  exact ⟨ran,DriverFirstState.stored first.fresh,same,same,took,asked,opened,sent.projected,cmd,fun f o l r e =>
    DriverPostOptions.fromStart f o l r e h first.fresh texts ran⟩

#print axioms fits
#print axioms fromStart
end LinkReference.Equivalence.DriverFrontRoot
