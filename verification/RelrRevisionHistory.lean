import RelrRevisionPlan
import RelrPlanner

/-!
The source planner can choose a minimal incoming set, a certified
object replacement or a complete replacement at each request. This
choice is independent of which
physical RELA writer is subsequently used to execute its requests.
-/
namespace Relr.Revision
open Elf Mixed SourceEdit

inductive Mode where
  | delta
  | full
  | objects (os : List Planner.Object)

abbrev Choice := Nat → Mode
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

def patch (mode : Mode) (p : Dual.Plan) (x : Request) :=
  match mode with
  | .delta => Delta.edit p x
  | .full => x.edit
  | .objects os => if Planner.certify os p x then Planner.plan os x else x.edit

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
  have same : eligible d p = eligible d q :=
    congrArg (fun w => eligible d {p with relr := {p.relr with words := w}}) h.words
  unfold propose
  rw [same]

theorem Same.report_eq (h : Same p q) (x : Request) : x.report p = x.report q := by
  simp only [Request.report,h.present,h.entries]

theorem patch_report (valid : Dual.Valid d p) (ok : Suitable d x) (mode : Mode) :
    (Dual.predict d p (patch mode p x)).2 = x.report p := by
  cases mode <;> rw [patch]
  · exact Delta.decision valid ok
  · rw [admission ok]
  · split
    · exact Planner.decision valid ok (Planner.certify_exact.mp ‹_›)
    · rw [admission ok]

theorem Same.step (h : Same p q) (valid : Dual.Valid d p) (ok : Suitable d x) (mode : Mode) :
    Same (Dual.predict d p (patch mode p x)).1
      (if (x.report q).ok then x.proposal q else q) := by
  have localStep : Same (Dual.predict d p (patch mode p x)).1
      (Dual.predict d p x.edit).1 := by
    cases mode <;> rw [patch]
    · obtain ⟨w,e,t⟩ := Delta.same valid ok
      exact ⟨w,e,t⟩
    · exact ⟨rfl,rfl,rfl⟩
    · split
      · rename_i cert
        have covered := Planner.certify_exact.mp cert
        rw [Planner.admission valid ok covered, admission ok]
        split
        · refine ⟨rfl,?_,rfl⟩
          simp only [Decisions.entries, Planner.proposal, Request.proposal,
            Refinement.canonicalEncoder, Planner.same_sites valid covered]
        · exact ⟨rfl,rfl,rfl⟩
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
