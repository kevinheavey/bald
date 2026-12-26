import LinkRoutesMir

/-! Shared labels for the exits of compute and compute_inner in
DriverPaths.loops and laying. A call after plan_tocs is an extra compute_impl,
not the first layout or an iteration of the GOT loop. -/
namespace LinkRoutes.ComputeExit

inductive Site where
  | tocs | branch | discarded | retry
  deriving DecidableEq

def callee : Site → String
  | .retry => "}::compute_retry<"
  | .tocs => "bald_layout::compute_impl<"
  | .branch => "bald_branch_chain::optimize<"
  | .discarded => "preflight::discarded<"

def follows : Site → Option String
  | .tocs => some "bald_layout::plan_tocs<"
  | _ => none

def reason : Site → String
  | .retry => "another architecture, or --optimize-bb-jumps"
  | .tocs => "several TOCs"
  | .branch => "--branch-to-branch"
  | .discarded => "--noinhibit-exec"

theorem listed (s : Site) : reason s ∈ exits := by cases s <;> decide

end LinkRoutes.ComputeExit

namespace LinkReference.Equivalence.DriverRouteEvidence
open LinkRoutes LinkSchedule

/-- First undecided call or exit after compute_impl. "check" means we
would need more evidence, not that the call must fail. Only the x86-64
fast path of extend_far_targets (bald-got-reach) is modelled. -/
inductive Next where
  | check (name : String)
  | leave (site : ComputeExit.Site)
  | foreign
  | settled
  deriving DecidableEq

/-- compute_impl can fail. Otherwise the GOT guard stops the loop before
the first retry and the final checks determine whether settled is emitted.
A check or leave needs a separate account outside these words. -/
def compute (r : Ready) (n : Next) : List Path :=
  let before : List Step := [.enter (.once r) (some true),.loop .farRound (some true)]
  ⟨[.enter (.once r) (some false)],false⟩ :: match n with
  | .settled => [⟨before ++ [did .settled],true⟩]
  | .foreign => [⟨before ++ [.foreign],false⟩]
  | _ => []

theorem compute_words (r : Ready) : ∀ w ∈ compute r .settled, w ∈ table (.compute r) ∧
    Event.foreign ∉ w.events := by
  cases r <;> decide

/-- LayoutPlan::compute without RELR packing calls compute_inner then
settle. The direct compute_inner runs prepare_base (or takes a replayable
copy), prepare_tail and finish. Each ? short-circuits on failure. -/
def planning (r : Ready) : List Path :=
  [⟨[.enter (.round r) (some false)],false⟩,
   ⟨[.enter (.round r) (some true),.enter .settle (some false)],false⟩,
   ⟨[.enter (.round r) (some true),.enter .settle (some true)],true⟩]

def directRound (r : Ready) : List Path :=
  let tail := fun (es : List Step) => [
    (⟨es ++ [.call .frames (some false)],false⟩ : Path),
    ⟨es ++ [did .frames,.enter .assign (some false)],false⟩,
    ⟨es ++ [did .frames,.enter .assign (some true)],true⟩]
  ⟨[.enter (.prepareBase r) (some false)],false⟩ ::
    (tail [.enter (.prepareBase r) (some true)] ++
     tail [did .bin,did .references,did .scan,did .place,did .shape])

theorem planning_words (r : Ready) : ∀ w ∈ planning r, w ∈ table (.rounds r) ∧
    Event.foreign ∉ w.events := by cases r <;> decide

theorem direct_words (r : Ready) : ∀ w ∈ directRound r, w ∈ table (.round r) ∧
    Event.foreign ∉ w.events := by cases r <;> decide

/-- Local observations for the other functions. The checker compares
words, but using its results for a run still trusts labelling, route
consistency, and avoidance of the other leaves. Failures outside stages
in those functions remain an explicit obligation on positive commands. -/
abbrev Words := Fn → List Path

def route (other : Words) (n : Next) : Words
  | .compute r => compute r n
  | .farRound => []
  | .rounds r => planning r
  | .round r => directRound r
  | f => other f

def Accounts (positive : Prop) (other : Words) : Prop :=
  ∀ f w, w ∈ other f → w ∈ table f ∧ (positive → Event.foreign ∉ w.events)

theorem accounts_route {positive other} (h : Accounts positive other) :
    Accounts positive (route other .settled) := by
  intro f w mem
  cases f <;> try exact h _ _ mem
  case farRound => cases mem
  case compute r => exact ⟨(compute_words r w mem).1,fun _ => (compute_words r w mem).2⟩
  case rounds r => exact ⟨(planning_words r w mem).1,fun _ => (planning_words r w mem).2⟩
  case round r => exact ⟨(direct_words r w mem).1,fun _ => (direct_words r w mem).2⟩

/-- Pass from local words to the actual nested, forked and repeated
schedule. In particular a failure in the ignored half of a fork counts. -/
theorem lift {positive : Prop} {t : Words} (h : Accounts positive t)
    {n f r as} (run : Within t n f r as) :
    Within table n f r as ∧ (positive → Atom.foreign ∉ as) := by
  induction n generalizing f r as with
  | zero => exact False.elim run
  | succ n ih =>
    obtain ⟨w,mem,ok,steps⟩ := run
    obtain ⟨here,pure_⟩ := h _ _ mem
    have rounds : ∀ {g b xs}, Rounds (Within t n g) b xs →
        Rounds (Within table n g) b xs ∧ (positive → Atom.foreign ∉ xs) := by
      intro g b xs loop
      induction loop with
      | done => exact ⟨.done,by simp⟩
      | failed a => exact ⟨.failed (ih a).1,(ih a).2⟩
      | next a _ more =>
        exact ⟨.next (ih a).1 more.1,fun p => by simp [(ih a).2 p,more.2 p]⟩
    have go : ∀ {es xs}, Runs (Within t n) es xs → (positive → Event.foreign ∉ es) →
        Runs (Within table n) es xs ∧ (positive → Atom.foreign ∉ xs) := by
      intro es xs events
      induction events with
      | nil => exact fun _ => ⟨.nil,by simp⟩
      | foreign _ rest =>
        intro clean
        have impossible : positive → False := fun p => clean p (by simp)
        exact ⟨.foreign (rest (fun p => (impossible p).elim)).1,fun p => (impossible p).elim⟩
      | call fits _ rest =>
        intro clean
        obtain ⟨a,b⟩ := rest (fun p m => clean p (.tail _ m))
        exact ⟨.call fits a,fun p => by simp [b p]⟩
      | enter fits sub _ rest =>
        intro clean
        obtain ⟨a,b⟩ := rest (fun p m => clean p (.tail _ m))
        exact ⟨.enter fits (ih sub).1 a,fun p => by simp [(ih sub).2 p,b p]⟩
      | fork x y left right mix _ rest =>
        intro clean
        obtain ⟨a,b⟩ := rest (fun p m => clean p (.tail _ m))
        exact ⟨.fork x y (ih left).1 (ih right).1 mix a,fun p => by
          simp [interleave_mem mix,(ih left).2 p,(ih right).2 p,b p]⟩
      | loop fits sub _ rest =>
        intro clean
        obtain ⟨a,b⟩ := rest (fun p m => clean p (.tail _ m))
        exact ⟨.loop fits (rounds sub).1 a,fun p => by simp [(rounds sub).2 p,b p]⟩
    obtain ⟨a,b⟩ := go steps pure_
    exact ⟨⟨w,here,ok,a⟩,b⟩

#print axioms compute_words
#print axioms lift
end LinkReference.Equivalence.DriverRouteEvidence
