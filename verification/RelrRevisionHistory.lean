import RelrRevisionPlan
import RelrSourceEditDelta

/-!
The source planner can choose a minimal incoming set or a complete
replacement at each request. This choice is independent of which
physical RELA writer is subsequently used to execute its requests.
-/
namespace Relr.Revision
open Elf Mixed SourceEdit

abbrev Choice := Nat → Bool
abbrev Event := Option (Binding × Dual.Report)

structure Program where
  edits : List Dual.Edit
  events : List Event

def reports (log : List Event) := log.filterMap (fun e => e.map Prod.snd)

/-- Latest accepted source, even across malformed inputs, unsupported
changes to fixed words and a refusal after either table check. -/
def active : Binding → List Event → Binding
  | r, [] => r
  | r, none :: es => active r es
  | r, some (next,report) :: es => active (if report.ok then next else r) es

def patch (delta : Bool) (p : Dual.Plan) (x : Request) :=
  if delta then Delta.edit p x else x.edit

def build (b : ByteArray) (d : Dual.Layouts) (choice : Choice) :
    Nat → Dual.Plan → List Job → Program
  | _, _, [] => ⟨[],[]⟩
  | n, p, j::js =>
    match propose b d p j with
    | none =>
      let tail := build b d choice (n+1) p js
      ⟨tail.edits, none :: tail.events⟩
    | some v =>
      let edit := patch (choice n) p v.request
      let (q,report) := Dual.predict d p edit
      let tail := build b d choice (n+1) q js
      ⟨edit :: tail.edits, some (v.binding j, report) :: tail.events⟩

/-- Independent forecast. Size and readability decide each report.
It never computes the delta, consults a writer or opens an updated file. -/
def forecast (b : ByteArray) (d : Dual.Layouts) : Dual.Plan → List Job → List Event
  | _, [] => []
  | p, j::js =>
    match propose b d p j with
    | none => none :: forecast b d p js
    | some v =>
      let report := v.request.report p
      let q := if report.ok then v.request.proposal p else p
      some (v.binding j, report) :: forecast b d q js

variable {b : ByteArray} {d : Dual.Layouts} {p q : Dual.Plan} {j : Job}
  {v : Proposal} {r : Binding}

theorem length (b : ByteArray) (d : Dual.Layouts) (p : Dual.Plan) (js : List Job) :
    (forecast b d p js).length = js.length := by
  induction js generalizing p with
  | nil => rfl
  | cons _ _ ih => rw [forecast]; split <;> simp only [List.length_cons,ih]

theorem forecast_prefix (b : ByteArray) (d : Dual.Layouts) (p : Dual.Plan) (xs ys : List Job) :
    (forecast b d p (xs ++ ys)).take xs.length = forecast b d p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.cons_append, forecast, forecast, List.length_cons]
    split <;> simp only [List.take_succ_cons, ih]

/-- These are the only parts of the old plan observed by the next
source request. RELA order and the pre-sort order of RELR sites may differ. -/
structure Same (p q : Dual.Plan) : Prop where
  words : p.relr.words = q.relr.words
  entries : Decisions.entries 8 p.relr = Decisions.entries 8 q.relr
  present : p.relr.present = q.relr.present

theorem Same.propose_eq (h : Same p q) (b : ByteArray) (d : Dual.Layouts) (j : Job) :
    propose b d p j = propose b d q j := by
  simp only [propose,eligible,h.words]

theorem Same.report_eq (h : Same p q) (x : Request) : x.report p = x.report q := by
  simp only [Request.report,h.present,h.entries]

theorem patch_report (valid : Dual.Valid d p) (ok : Suitable d x) (delta : Bool) :
    (Dual.predict d p (patch delta p x)).2 = x.report p := by
  unfold patch
  split
  · exact Delta.decision valid ok
  · rw [admission ok]

theorem Same.step (h : Same p q) (valid : Dual.Valid d p) (ok : Suitable d x) (delta : Bool) :
    Same (Dual.predict d p (patch delta p x)).1
      (if (x.report q).ok then x.proposal q else q) := by
  have localStep : Same (Dual.predict d p (patch delta p x)).1
      (Dual.predict d p x.edit).1 := by
    unfold patch
    split
    · obtain ⟨w,e,t⟩ := Delta.same valid ok
      exact ⟨w,e,t⟩
    · exact ⟨rfl,rfl,rfl⟩
  rw [admission ok, h.report_eq] at localStep
  have consistent : Same (if (x.report q).ok then x.proposal p else p)
      (if (x.report q).ok then x.proposal q else q) := by
    split
    · exact ⟨by simp only [Request.proposal,h.words], rfl, rfl⟩
    · exact h
  exact ⟨localStep.words.trans consistent.words, localStep.entries.trans consistent.entries,
    localStep.present.trans consistent.present⟩

theorem decisions (b : ByteArray) (choice : Choice) (n : Nat)
    (valid : Dual.Valid d p) (h : Same p q) (js : List Job) :
    (build b d choice n p js).events = forecast b d q js := by
  induction js generalizing n p q with
  | nil => rfl
  | cons j js ih =>
    rw [build,forecast,← h.propose_eq]
    cases prop : propose b d p j with
    | none => exact congrArg (none :: ·) (ih (n+1) valid h)
    | some v =>
      have ok := (checked prop).suitable
      have step := ih (n+1) (Delta.valid valid _) (h.step valid ok (choice n))
      simp only [step,patch_report valid ok,h.report_eq]

end Relr.Revision
