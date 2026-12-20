import RelrDualDisk

/-!
Logical and physical executions of mixed edits. The predictor never opens
a file. The physical execution never consults the predictor and does not
carry a logical plan or a pair of cached offsets from one edit to the next.
-/

namespace Relr.Dual

open History Refinement Store FileHistory MappedHistory Directory

inductive Report where
  | leftRefused (reason : Status)
  | rightRefused
  | both (packedBytes explicitBytes : Nat)
  deriving Repr, DecidableEq

def Report.ok : Report → Bool
  | .both _ _ => true
  | _ => false

def verdict (d : Layouts) (e : Edit) (sites : List Nat) (rows : Rows) : Status → Report
  | .published n =>
    if screen d e sites rows then .both n (24 * rows.length) else .rightRefused
  | fail => .leftRefused fail

def candidate (d : Layouts) (p : Plan) (e : Edit) : Plan × Status :=
  let result := Decisions.predict 8 false p.relr (command 8 d.left e.request)
  (⟨result.1, e.next p.rela⟩, result.2)

def assess (d : Layouts) (e : Edit) (v : Plan × Status) :=
  verdict d e (canonical v.1.relr.sites) v.1.rela v.2

def predict (d : Layouts) (p : Plan) (e : Edit) : Plan × Report :=
  let v := candidate d p e
  let result := assess d e v
  (if result.ok then v.1 else p, result)

def listWrites (l r : Layout) (e : Edit) (table : List Nat) (rows : Rows) (code : Status) :=
  putAll (batch 8 false l e.request table code) ++
  putAll (FileHistory.publication 8 false r e.address (encodeRela rows))

def expected (d : Layouts) (p : Plan) (e : Edit) :=
  let v := candidate d p e
  if (assess d e v).ok then
    listWrites d.left d.right e (Decisions.render 8 false v.1.relr).image.table v.1.rela v.2
  else []

/-- A single queue is formed only after both new tables have passed.
No RELR addends leak into the output of a late RELA refusal. -/
def prepare (d : Layouts) (e : Edit) (s : Snapshot) : List Write × Report :=
  let v := attempt 8 false (production 8) s.state (command 8 s.left e.request)
  let rows := e.next s.rows
  let result := verdict d e (readWire 8 false v.1.image.table) rows v.2
  let ws := listWrites s.left s.right e v.1.image.table rows v.2
  (if result.ok then ws else [], result)

variable {d : Layouts} {p : Plan} {f : File} {e : Edit}

theorem predict_correct (valid : Valid d p) (e : Edit) :
    let cand := candidate d p e
    attempt 8 false (production 8) (Decisions.render 8 false p.relr)
        (command 8 d.left e.request) = (Decisions.render 8 false cand.1.relr, cand.2) ∧
      Decisions.Valid 8 cand.1.relr := by
  obtain ⟨eq, ok⟩ := Decisions.checkpoint 8 (.inr rfl) false p.relr valid.packed
    [command 8 d.left e.request]
  simp only [run, Decisions.forecast, Prod.mk.injEq, List.cons.injEq, and_true] at eq
  exact ⟨Prod.ext eq.1 eq.2, ok⟩

theorem prepare_exact (valid : Valid d p) (e : Edit) :
    prepare d e ⟨d.left, d.right, Decisions.render 8 false p.relr, p.rela⟩ =
      (expected d p e, (predict d p e).2) := by
  obtain ⟨eq, ok⟩ := predict_correct valid e
  simp only [prepare, eq, rendered _ ok]
  rfl

theorem candidate_exact (static : Static d) (ok : Allowed d e) (r : Ready d p f) :
    let v := candidate d p e
    (packedStep d f e).2 = v.2 ∧
    reopen 8 false d.left (packedStep d f e).1 = Decisions.render 8 false v.1.relr ∧
    listWrites d.left d.right e (Decisions.render 8 false v.1.relr).image.table v.1.rela v.2 =
      combined d f e v.1.rela := by
  have exactStep := step_exact (d := d.left) (safe_of_check static.left) false (disk f) e.request
    (ready_of_permitted static.left _ ok.left)
  have eq := (predict_correct r.valid e).1
  rw [r.packed, eq] at exactStep
  refine ⟨?_, exactStep, ?_⟩
  · simp only [packedStep, FileHistory.step, r.packed, eq]
  · simp only [combined, issued, r.packed, eq]
    rfl

theorem screened_success
    (status : (packedStep d f e).2 = (candidate d p e).2)
    (pass : (assess d e (candidate d p e)).ok) :
    (∃ n, (packedStep d f e).2 = .published n) ∧
    screen d e (canonical (candidate d p e).1.relr.sites) (candidate d p e).1.rela := by
  rw [status]
  unfold assess at pass
  cases h : (candidate d p e).2 <;> simp only [h, verdict, Report.ok, Bool.false_eq_true] at pass <;>
    try contradiction
  by_cases hcheck : screen d e (canonical (candidate d p e).1.relr.sites) (candidate d p e).1.rela
  · exact ⟨⟨_, rfl⟩, hcheck⟩
  · simp [hcheck] at pass

theorem transition (static : Static d) (ok : Allowed d e) (r : Ready d p f) :
    InBounds d.left (expected d p e) ∧
    Ready d (predict d p e).1 (queue f (expected d p e)) ∧
    ((predict d p e).2.ok = false → expected d p e = []) := by
  by_cases pass : (assess d e (candidate d p e)).ok
  · obtain ⟨status, opened, writes⟩ := candidate_exact static ok r
    obtain ⟨⟨_, status'⟩, checked⟩ := screened_success status pass
    obtain ⟨valid, fit⟩ := screened (p := (candidate d p e).1) (predict_correct r.valid e).2 checked
    simp only [expected, predict, pass, ite_true, Bool.true_eq_false, false_implies, and_true, writes]
    exact ⟨combined_bound static ok fit, combined_ready static ok r status' opened valid fit⟩
  · simp only [expected, predict, ite_eq_right pass, queue_nil]
    exact ⟨by simp [InBounds], r, fun _ => trivial⟩

def forecast (d : Layouts) : Plan → List Edit → Plan × List Report
  | p, [] => (p, [])
  | p, e :: es =>
    let (q, result) := predict d p e
    let (last, log) := forecast d q es
    (last, result :: log)

def history (d : Layouts) : Plan → List Edit → List Write
  | _, [] => []
  | p, e :: es => expected d p e ++ history d (predict d p e).1 es

structure Output where
  file : File
  log : List Report
  trace : List Write

def runCold (d : Layouts) (schedule : Scheduler) :
    Nat → File → List Edit → Option Output
  | _, f, [] => some ⟨f, [], []⟩
  | i, f, e :: es => do
    let s ← scan d f
    let (ws, result) := prepare d e s
    let order := schedule i ws
    let (g, ok) := dispatch s.left f order
    if !ok then none else
      let out ← runCold d schedule (i+1) g es
      return ⟨out.file, result :: out.log, (order.workers ++ serial ws order.order) ++ out.trace⟩

/-- Every physical run, regardless of the scheduler used at each
attempt, has exactly the predicted file and report log. It never takes
the failure branch of the checked byte store. At each offset the list
of all byte values written there is also schedule-independent. -/
theorem scheduled (static : Static d) (r : Ready d p f) (es : List Edit)
    (allowed : ∀ e ∈ es, Allowed d e) (schedule : Scheduler) (i : Nat) :
    let predicted := forecast d p es
    let w := history d p es
    Ready d predicted.1 (queue f w) ∧ InBounds d.left w ∧
    ∃ trace, runCold d schedule i f es = some ⟨queue f w, predicted.2, trace⟩ ∧
      ∀ a, events a trace = events a w := by
  induction es generalizing p f i with
  | nil => exact ⟨r, by simp [history, InBounds], [], rfl, fun _ => rfl⟩
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨bound, next, _⟩ := transition static allowed.1 r
    obtain ⟨ready, later, trace, cold, log⟩ := ih next allowed.2 (i+1)
    let ws := expected d p e
    let plan := schedule i ws
    have fit : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (bound a ha).1
    have dispatches : dispatch d.left f plan = (queue f ws, true) := by
      rw [dispatch, store_scheduled _ _ _ _ plan.perm plan.sorted _ _ plan.parallel fit,
        commit_ok _ fit]
    simp only [forecast, history, queue_append]
    refine ⟨ready, ?_, (plan.workers ++ serial ws plan.order) ++ trace, ?_, ?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (bound a) (later a)
    · rw [runCold, scan_exact r]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [prepare_exact r.valid]
      dsimp only [plan, ws] at dispatches ⊢
      rw [dispatches]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, cold, Option.bind_some]
      rfl
    · intro a
      rw [events_append, events_append a (expected d p e), log,
        scheduled_events _ _ plan.perm plan.sorted _ _ plan.parallel]

theorem log_length (d : Layouts) (p : Plan) (es : List Edit) :
    (forecast d p es).2.length = es.length := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => simp [forecast, ih]

theorem refusal (d : Layouts) (p : Plan) (e : Edit) (fail : (predict d p e).2.ok = false) :
    (predict d p e).1 = p ∧ expected d p e = [] := by
  simp only [predict] at fail
  simp [predict, expected, fail]

/-- Every prefix is a valid new checkpoint and can be used to restart
an entirely different sequence, including an empty one. -/
theorem restart (d : Layouts) (p : Plan) (xs ys : List Edit) :
    let first := forecast d p xs
    let last := forecast d first.1 ys
    forecast d p (xs ++ ys) = (last.1, first.2 ++ last.2) ∧
    history d p (xs ++ ys) = history d p xs ++ history d first.1 ys := by
  induction xs generalizing p with
  | nil => simp [forecast, history]
  | cons x xs ih =>
    obtain ⟨reports, writes⟩ := ih (predict d p x).1
    rw [List.cons_append]
    simp only [forecast, history, reports, writes, List.append_assoc]
    exact ⟨rfl, trivial⟩

end Relr.Dual
