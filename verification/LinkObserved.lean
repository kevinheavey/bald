import IndexedList
import LinkPipeline

/-! Recognize the complete ordered observation stream for a static invocation.
A fast success bypasses expansion. A declined replacement still runs the
ordinary mode check before full expansion. Unknown sequences fail closed. -/
namespace LinkObjects.Observed
open Production Production.Pipeline LinkPlan

inductive Kind where
  | cold | retry | nullHit | patch | replace | reject | rejectAfterRetry
  deriving DecidableEq, Repr

def casesToCheck : List Kind := [.cold,.retry,.nullHit,.patch,.replace,.reject,.rejectAfterRetry]

def Kind.route : Kind → String
  | .cold | .retry => "full"
  | .nullHit => "null"
  | .patch => "patch"
  | .replace => "replace"
  | .reject | .rejectAfterRetry => "rejected"

def Kind.warm : Kind → Bool
  | .nullHit | .patch | .replace => true
  | _ => false

def Kind.success (k : Kind) : Bool := k.route != "rejected"

def Kind.probe : Kind → List String
  | .cold | .reject => ["plan full","mode none","fast none"]
  | .retry | .rejectAfterRetry => ["plan full","replace err","mode none","fast none"]
  | .nullHit => ["plan null","mode ok","fast ok"]
  | .patch => ["plan patch","mode ok","fast ok"]
  | .replace => ["plan full","replace ok","fast ok"]

def Kind.attempt : Kind → LinkDispatch.Attempt
  | .retry | .rejectAfterRetry => .err
  | .replace => .ok
  | _ => .absent

def Kind.verdict : Kind → LinkDispatch.Verdict
  | .patch => .patchOk
  | .nullHit => .nullOk
  | _ => .full

def Kind.answer (k : Kind) : LinkDispatch.Event := if k.warm then .success else .decline

def Kind.backend (k : Kind) : LinkDispatch.Trace :=
  if k.warm then [.fast,.some,.propagate] else expanded

def Kind.runtime (k : Kind) : LinkTransaction.Trace :=
  if k.success then [.linked] ++ (if k.warm then [.dependencies] else []) ++
    [.complete,.ok,.commit,.accepted,.finish,.success]
  else [.backendError,.rollback,.abandon,.failure]

def Kind.complete (k : Kind) : LinkTransaction.Trace :=
  if k.success then [.validate,.reports,.publish,.ok,.success] else []

def Kind.commit (k : Kind) : LinkTransaction.Trace :=
  if k.success then [.publish,.ok,.clear,.success] else []

/-- The only mapped modes here are ones exercised by these fixture commands.
No map replay or lazy patch is assumed to have completed off trace. -/
def Kind.calls (k : Kind) : Calls :=
  ⟨.absent,k.attempt,k.verdict,.absent,k.answer,k.success,k.backend,k.runtime,k.complete,k.commit,
   by cases k <;> decide,
   by cases k <;> decide,
   by cases k <;> simp [backend,answer,warm,expanded,LinkDispatch.follows],
   by cases k <;> decide,
   by cases k <;> simp [runtime,success,route,backendOk,backend,warm,expanded,answer],
   by cases k <;> decide, by cases k <;> decide, by cases k <;> decide, by cases k <;> decide⟩

def header (v : Invocation) (r : LinkInputs.Report) : List String :=
  let value := (r.source.setting.map toString).getD "-"
  let script := r.script.getD "-"
  ["argv " ++ String.intercalate " " v.args,
   s!"config {r.source.gc.toNat} {value} {script} " ++
     String.intercalate " " (r.regular ++ r.archive.toList)]

/-- Physical ordinals exclude the synthetic absolute command definition.
The file table has input order, which can differ from archive demand order. -/
def ordinals (i : LinkResolve.Input) (skip : Nat) : List Nat :=
  let files := i.regular.drop skip ++ i.archive
  (files.indexed.filter (fun p => (LinkResolve.select i).contains p.2)).map Prod.fst

def units (r : LinkInputs.Report) (i : LinkResolve.Input) : List String :=
  let selected := ordinals i r.source.setting.toList.length
  r.regular.map ("unit object " ++ ·) ++
    List.replicate r.source.archive.length ("unit member " ++ r.archive.getD "-") ++
    ["prepare ok","selected " ++ String.intercalate " " (selected.map toString)]

def Kind.lines (k : Kind) (v : Invocation) (r : LinkInputs.Report) (i : LinkResolve.Input) :=
  header v r ++ k.probe ++
  (if k.warm then [] else units r i ++ [if k.success then "finish ok" else "finish err"]) ++
  (if k.success then ["link ok"] ++ (if k.warm then ["cached"] else []) ++
    ["dependencies","reports ok","publish ok","complete ok","commit ok"]
   else ["link err","rollback ok","abandon cold"])

structure Record where
  route : String
  lines : List String
  raw : List ByteArray

def Matches (record : Record) (k : Kind) (v : Invocation) (r : LinkInputs.Report)
    (i : LinkResolve.Input) : Prop :=
  record.route = k.route ∧ record.lines = k.lines v r i ∧
  record.raw.map ByteArray.data =
    (if k.warm then [] else (r.source.regular ++ r.source.archive).map ByteArray.data)

def identify (record : Record) (v : Invocation) (r : LinkInputs.Report)
    (i : LinkResolve.Input) : ResultOf {k : Kind // Matches record k v r i} := do
  for k in casesToCheck do
    if h : record.route = k.route ∧ record.lines = k.lines v r i ∧
        record.raw.map ByteArray.data =
          (if k.warm then [] else (r.source.regular ++ r.source.archive).map ByteArray.data) then
      return ⟨k,h⟩
  throw "inconsistent invocation, units, selection or call sequence"

variable {v : Invocation} {a : Driver.Approval v} {e : Evidence} {record : Record}

/-- The observed route determines the reconstruction branch. Even a
successful fast link must pass the same snapshot and placement checks. -/
theorem success (c : Checked a e) {k : Kind}
    (seen : Matches record k v e.report c.job.source.input) (ok : k.success)
    (old : State) (extra : Cache) :
    let s := c.job.source
    let rev : Revision := ⟨s,c.proposal,a.file.size,c.proposal,a.file.size,record.route != "full",extra⟩
    let result := LinkComdat.stepMir old rev
    (record.route = "full" → record.raw.map ByteArray.data =
      (e.report.source.regular ++ e.report.source.archive).map ByteArray.data) ∧
    .publish ∈ k.calls.complete ∧ .rollback ∉ k.calls.runtime ∧
    result.1 = (if record.route == "full" then .full else .patch) ∧
    Correct s result.2.out ∧ (∀ row ∈ result.2.cache, usable s.input row.key row) ∧
    ∀ l n o, rebuild s l n = some o → observations result.2.out = observations o := by
  intro s rev result
  have done : k.calls.runtime.getLast? = some .success := by
    cases k <;> first | rfl | contradiction
  obtain ⟨_,_,choice,noRollback,pub,_,_,_,correct,cache,fresh⟩ := Pipeline.certified c k.calls done old extra
  have same : (record.route != "full") = k.calls.reuse := by
    rw [seen.1]
    cases k <;> first | rfl | contradiction
  dsimp only [result,rev,s]
  rw [same]
  refine ⟨?_,pub,noRollback,?_,correct,cache,fresh⟩
  · rw [seen.1,seen.2.2]
    cases k <;> simp [Kind.route,Kind.warm]
  · rw [seen.1]
    rcases choice with ⟨answer,_,which⟩ | ⟨answer,_,which⟩
    all_goals rw [which]; cases k <;> first | rfl | contradiction

theorem rejected {k : Kind} (bad : k.success = false) :
    .rollback ∈ k.calls.runtime ∧ .abandon ∈ k.calls.runtime ∧ .finish ∉ k.calls.runtime := by
  apply (Calls.failure k.calls ?_ ?_).1
  · cases k <;> decide
  · cases k <;> first | contradiction | decide

/-- Match the failure trace and both executable snapshots to a single
source. Calling rollback alone would say nothing about byte preservation. -/
theorem refusal {k : Kind} {report : LinkInputs.Report} {i parts prior after result}
    (observed : Matches record k v report i) (route : record.route = "rejected")
    (inputs : LinkInputs.check v report = .ok ())
    (parsed : decode report.source.regular report.source.archive report.source.setting = .ok (i,parts))
    (checked : accept [] ⟨report.source,.rejected prior after,[]⟩ = .ok result) :
    (∃ cmd, LinkConfig.parse v.args = .ok cmd ∧ v.inputs cmd = .ok report.source) ∧
    record.raw.map ByteArray.data = (report.source.regular ++ report.source.archive).map ByteArray.data ∧
    .rollback ∈ k.calls.runtime ∧ .abandon ∈ k.calls.runtime ∧
    prior = after ∧ ¬LinkResolve.Sound i := by
  obtain ⟨cmd,p,_,_,_,_,source⟩ := LinkInputs.exact_source inputs
  rw [observed.1] at route
  have bad : k.success = false := by simp [Kind.success,route]
  obtain ⟨rb,ab,_⟩ := rejected bad
  obtain ⟨eq,j,_,h,invalid⟩ := accept_sound checked
  change decode report.source.regular report.source.archive report.source.setting = .ok (j,_) at h
  rw [parsed] at h
  cases h
  refine ⟨⟨cmd,p,source⟩,?_,rb,ab,eq,invalid⟩
  rw [observed.2.2]
  cases k <;> first | rfl | contradiction

end LinkObjects.Observed
