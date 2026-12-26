import IncrementalElf
import LinkPatchSettlement

/-! Stream 11. One ordinary executable, indexed by generation (a Revision
labels its bytes and the record saved for that publication). A label is not
a claim that the cache file, reports or even the same inode survived.
Patches here use the visible generation, not a separately retained copy. -/
namespace IncrementalElf.Failure
open LinkPatch.Completion LinkPatch.Settlement
variable {F N S : Type} {m : Model F N S} {a b : Revision F N S}

/-- The declined offer left the executable alone and expansion uses a
private working file. This is a filesystem premise, not a consequence of
the dispatch verdict. A fast patch has already published before completion. -/
inductive Route where
  | expanded (swap : LinkRollback.Trace) (undo : Bool)
  | patched (whereAt : Location)

def Route.fast : Route → Bool
  | .expanded .. => false
  | .patched _ => true

structure Attempt (F N S : Type) where
  route : Route
  stop : Stop
  candidate : Revision F N S
  change : LinkRollback.Change (Revision F N S)

variable {x : Attempt F N S} {old : Option (Revision F N S)}

def Attempt.calls (x : Attempt F N S) := LinkPatch.Completion.calls x.route.fast x.stop

def Attempt.mode (x : Attempt F N S) : Mode := if x.calls.reuse then .patch else .fallback

theorem reuse (x : Attempt F N S) : x.calls.reuse = x.route.fast := by
  unfold Attempt.calls
  cases x.route.fast <;> exact rfl

/-- Both routes reach completion. In particular a dispatch decline is not
itself a failed invocation, and fast success need not mean native success. -/
theorem dispatch_result (x : Attempt F N S) :
    LinkDispatch.run .absent .absent x.calls.verdict .absent = [some x.calls.answer] ∧
    (x.calls.runtime.getLast? = some .success ↔ x.stop = .success) ∧
    (x.stop ≠ .success → .rollback ∈ x.calls.runtime ∧ .abandon ∈ x.calls.runtime ∧
      .finish ∉ x.calls.runtime) := by
  refine ⟨?_,success _ _,fun bad => rollback _ bad⟩
  rw [LinkDispatch.fast_result]
  unfold Attempt.calls
  cases x.route.fast <;> rfl

def request (b : Revision F N S) (s : Stop) (w : LinkRollback.Trace) (u : Bool) :
    LinkRollback.Request (Revision F N S) := ⟨b,false,w,u,s.ok⟩

def outcome (old : Option (Revision F N S)) (x : Attempt F N S) :=
  match x.route with
  | .expanded w u => LinkRollback.finish old (request x.candidate x.stop w u) x.change
  | .patched loc => settle loc x.candidate x.stop x.change

/-- A dependency error precedes the first rename. A sibling may fail
before or after this item. At commit the installation already succeeded.
Stable includes successful undo if a two-rename installation failed. -/
def Stable (old : Option (Revision F N S)) (x : Attempt F N S) : Prop :=
  match x.route with
  | .expanded w u =>
    LinkRollback.Good old (request x.candidate x.stop w u) ∧
    (old = none → .exists ∉ w) ∧ (x.stop = .dependency → w = []) ∧
    (x.stop = .commit → LinkRollback.installed w)
  | .patched _ => old.isSome

/-- Do not confuse the error from completion with a second error while
compensating. In the fast case successful compensation means *absence*. -/
theorem effect (stable : Stable old x) (clean : (outcome old x).failed = false) :
    (outcome old x).visible = if x.stop = .success then some x.candidate
      else if x.route.fast then none else old := by
  unfold Stable at stable
  unfold outcome at clean ⊢
  cases h : x.route <;> rw [h] at stable clean <;> dsimp only at stable clean ⊢
  · rw [LinkRollback.finish_ok stable.1 _ clean, LinkRollback.finish_exact stable.1]
    by_cases ok : x.stop = .success <;> simp [request,LinkRollback.initial,Route.fast,Stop.ok,ok]
  · rename_i loc
    by_cases ok : x.stop = .success
    · rw [ok,(committed loc _ _).2.2]
      rfl
    · simp only [settle,Stop.ok,decide_eq_true_eq,ite_eq_right ok,
        (publication x.candidate).2.2.2.2] at clean ⊢
      rw [LinkRollback.reverse_ok _ _ clean]
      rfl

/-- A failed candidate needs neither a Step nor any valid record.
Only actual successes supply a new Saved witness. A patch needs the
previous record available for the opening in Step, independently of rollback. -/
def Legal (m : Model F N S) (old : Option (Revision F N S)) (x : Attempt F N S) : Prop :=
  Stable old x ∧ (outcome old x).failed = false ∧
    (x.stop = .success → Spec m x.candidate ∧ Saved m x.candidate ∧
      if x.route.fast then ∃ prior, old = some prior ∧ Step m prior x.candidate .patch
      else x.candidate.link.output.bytes = x.candidate.fresh ∧
        ReplacedLink.Sound x.candidate.layout ∧ ChangedNames.Sound x.candidate.names x.candidate.record)

def run : Option (Revision F N S) → List (Attempt F N S) → Option (Revision F N S)
  | old, [] => old
  | old, x :: xs => run (outcome old x).visible xs

def Valid (m : Model F N S) : Option (Revision F N S) → List (Attempt F N S) → Prop
  | _, [] => True
  | old, x :: xs => Legal m old x ∧ Valid m (outcome old x).visible xs

def erase : List (Attempt F N S) → List (Revision F N S × Mode)
  | [] => []
  | x :: xs => if x.calls.runtime.getLast? = some .success then (x.candidate,x.mode) :: erase xs else erase xs

def latest : Revision F N S → List (Revision F N S × Mode) → Revision F N S
  | a, [] => a
  | _, (b,_) :: rest => latest b rest

/-- Whether the last committed generation still has a visible name. -/
def present : Bool → List (Attempt F N S) → Bool
  | p, [] => p
  | p, x :: xs => present (if x.stop = .success then true else if x.route.fast then false else p) xs

variable {xs ys : List (Attempt F N S)}

theorem project {p : Bool} (ok : Valid m (if p then some a else none) xs) :
    History m a ((erase xs).map Prod.fst) ((erase xs).map Prod.snd) ∧
    run (if p then some a else none) xs =
      if present p xs then some (latest a (erase xs)) else none := by
  induction xs generalizing a p with
  | nil => exact ⟨.nil _,rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨stable,clean,cert⟩,tail⟩ := ok
    have result := effect stable clean
    rw [run,result,erase,present]
    simp only [(dispatch_result x).2.1]
    rw [result] at tail
    by_cases yes : x.stop = .success
    · simp only [yes,↓reduceIte,List.map_cons,latest] at tail ⊢
      obtain ⟨spec,saved,step⟩ := cert yes
      have actual : Step m a x.candidate x.mode := by
        rw [Attempt.mode,reuse]
        split <;> rename_i fast
        · rw [ite_eq_left fast] at step
          obtain ⟨prior,h,patch⟩ := step
          cases p
          · contradiction
          · obtain rfl := Option.some.inj h
            exact patch
        · rw [ite_eq_right fast] at step
          exact .fallback step.1 step.2.1 step.2.2
      obtain ⟨history,visible⟩ := ih (a := x.candidate) (p := true) tail
      exact ⟨.cons spec saved actual history,visible⟩
    · simp only [ite_eq_right yes] at tail ⊢
      cases fast : x.route.fast <;> rw [fast] at tail
      · exact ih (a := a) (p := p) tail
      · exact ih (a := a) (p := false) tail

theorem history (ok : Valid m (some a) xs) :
    History m a ((erase xs).map Prod.fst) ((erase xs).map Prod.snd) :=
  (project (a := a) (p := true) ok).1

theorem valid_append (old : Option (Revision F N S)) :
    Valid m old (xs ++ ys) ↔ Valid m old xs ∧ Valid m (run old xs) ys := by
  induction xs generalizing old with
  | nil => simp [Valid,run]
  | cons x xs ih => simp only [List.cons_append,Valid,run,ih,and_assoc]

/-- Arbitrarily many rejected private installations, including those
which reached a sibling or commit failure, preserve the generation. -/
theorem preserved (ok : Valid m old xs)
    (failed : ∀ x ∈ xs, x.stop ≠ .success ∧ x.route.fast = false) :
    run old xs = old ∧ erase xs = [] := by
  induction xs generalizing old with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨bad,cold⟩ := failed x List.mem_cons_self
    obtain ⟨⟨stable,clean,_⟩,tail⟩ := ok
    have same := effect stable clean
    simp only [ite_eq_right bad,cold,Bool.false_eq_true,↓reduceIte] at same
    rw [same] at tail
    rw [run,same,erase,ite_eq_right (mt (dispatch_result x).2.1.mp bad)]
    exact ih tail (fun y hy => failed y (List.mem_cons_of_mem _ hy))

/-- An empty prefix needs the initial image for the upcoming patch.
A prefix beginning with a successful fallback needs no initial readiness. -/
theorem latest_ready {ps : List (Revision F N S × Mode)}
    (start : (ps.map Prod.snd).head? ≠ some .fallback → Ready m a)
    (h : History m a (ps.map Prod.fst) (ps.map Prod.snd)) : Ready m (latest a ps) := by
  induction ps generalizing a with
  | nil => exact start (by simp)
  | cons p ps ih =>
    cases p
    cases h with
    | cons spec saved step tail =>
      exact ih (fun _ => advance (fun patch => start (by dsimp at patch; simp [patch])) spec saved step) tail

/-- Identify the input to the write proof, including the bytes *seen*
by the candidate. The old and new outputs need not be equal. -/
theorem previous (start : Ready m a) (spec : Spec m b) (step : Step m a b .patch) :
    Writes a.layout b.layout a.link.output.bytes b.link.output.bytes := by
  cases step with
  | patch opened trust allowed coverage plan =>
    obtain rfl := Option.some.inj (opened.symm.trans start.opens)
    have same := RelinkAllowed.stays start.notes trust allowed
    have right := (ChangedNames.right start.names spec.names start.sound (coverage same)).1
    exact same.output ▸ plan right

/-- Split immediately before any successful patch. Neither a failed
candidate nor an older successful link can replace the most recent
publication in its write plan. A separate retained-copy protocol would
require an additional case when the executable is absent. -/
theorem next_patch (start : ((erase xs).map Prod.snd).head? ≠ some .fallback → Ready m a)
    (ok : Valid m (some a) (xs ++ x :: ys))
    (fast : x.route.fast) (yes : x.stop = .success) :
    let prior := latest a (erase xs)
    run (some a) xs = some prior ∧ Ready m prior ∧ Step m prior x.candidate .patch ∧
      Writes prior.layout x.candidate.layout prior.link.output.bytes x.candidate.link.output.bytes ∧
      Ready m x.candidate := by
  obtain ⟨prefixOk,⟨⟨_,_,cert⟩,_⟩⟩ := (valid_append _).mp ok
  obtain ⟨spec,saved,step⟩ := cert yes
  rw [ite_eq_left fast] at step
  obtain ⟨prior,live,patch⟩ := step
  obtain ⟨h,state⟩ := project (a := a) (p := true) prefixOk
  have ready := latest_ready start h
  change run (some a) xs = _ at state
  rw [live] at state
  split at state
  · obtain rfl := Option.some.inj state
    exact ⟨live,ready,patch,previous ready spec patch,advance (fun _ => ready) spec saved patch⟩
  · contradiction

/-- In contrast, if a fast installation has been rolled back, another
visible-image patch cannot immediately follow, even with a good record. -/
theorem missing (ok : Legal m old x) (fast : x.route.fast) (bad : x.stop ≠ .success)
    {y : Attempt F N S} (again : y.route.fast) :
    (outcome old x).visible = none ∧ ¬ Valid m old (x :: y :: ys) := by
  have gone := effect ok.1 ok.2.1
  rw [ite_eq_right bad,ite_eq_left fast] at gone
  refine ⟨gone,?_⟩
  rintro ⟨_,⟨stable,_⟩,_⟩
  rw [gone] at stable
  unfold Stable at stable
  cases r : y.route <;> rw [r] at stable again
  · contradiction
  · contradiction

#print axioms dispatch_result
#print axioms effect
#print axioms project
#print axioms history
#print axioms preserved
#print axioms next_patch
#print axioms missing
end IncrementalElf.Failure
