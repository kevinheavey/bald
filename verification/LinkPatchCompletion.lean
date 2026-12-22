import LinkPipeline

/-! Compose a successful patch offer (or a declined patch followed by
successful full expansion) with the native completion protocol. This
fixture requests a dependency report. The earlier patch publication is
distinct from the later publication of the remaining outputs. -/
namespace LinkPatch.Completion
open LinkObjects.Production.Pipeline LinkTransaction

inductive Stop where
  | success | dependency | sibling | commit
  deriving DecidableEq, Repr

def Stop.ok (s : Stop) := decide (s = .success)

def Stop.report : Stop → LinkTransaction.Trace
  | .dependency => [.validate,.reports,.dependency,.dependencyError,.failure]
  | .sibling => [.validate,.reports,.dependency,.dependencyOk,.publish,.err,.failure]
  | .commit | .success => [.validate,.reports,.dependency,.dependencyOk,.publish,.ok,.success]

def Stop.commitPath : Stop → LinkTransaction.Trace
  | .success => [.publish,.ok,.clear,.success]
  | .commit => [.publish,.err,.retain,.failure]
  | _ => []

def Stop.path (s : Stop) (fast : Bool) : LinkTransaction.Trace :=
  [.linked] ++ (if fast then [.dependencies] else []) ++
  (match s with
   | .success | .commit => [.complete,.ok,.commit]
   | .dependency | .sibling => [.complete,.err]) ++
  if s.ok then [.accepted,.finish,.success] else [.refused,.rollback,.abandon,.failure]

def calls (fast : Bool) (s : Stop) : Calls :=
  ⟨.absent,.absent,if fast then .patchOk else .patchError,.absent,
    if fast then .success else .decline,true,
    if fast then [.fast,.some,.propagate] else expanded,s.path fast,s.report,s.commitPath,
    by cases fast <;> decide,
    by cases fast <;> decide,
    by cases fast <;> simp [expanded,LinkDispatch.follows],
    by cases fast <;> cases s <;> decide,
    by cases fast <;> cases s <;> simp [backendOk,expanded,Stop.path,Stop.ok],
    by cases fast <;> cases s <;> decide,
    by cases fast <;> cases s <;> decide,
    by cases fast <;> cases s <;> decide,
    by cases fast <;> cases s <;> decide⟩

theorem dispatch (s : Stop) :
    (calls true s).reuse ∧ (calls true s).backend = [.fast,.some,.propagate] ∧
    (calls false s).reuse = false ∧ (calls false s).backend = expanded ∧
    (calls false s).verdict = .patchError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem success (fast : Bool) (s : Stop) :
    (calls fast s).runtime.getLast? = some .success ↔ s = .success := by
  cases fast <;> cases s <;> decide

theorem accepted (fast : Bool) :
    .publish ∈ (calls fast .success).complete ∧
    (calls fast .success).commit = [.publish,.ok,.clear,.success] ∧
    .rollback ∉ (calls fast .success).runtime := by
  obtain ⟨_,no,_,pub,_,endPath⟩ := (calls fast .success).success ((success fast _).mpr rfl)
  exact ⟨pub,endPath,no⟩

theorem rollback (fast : Bool) {s : Stop} (h : s ≠ .success) :
    .rollback ∈ (calls fast s).runtime ∧ .abandon ∈ (calls fast s).runtime ∧
    .finish ∉ (calls fast s).runtime :=
  ((calls fast s).failure (by cases fast <;> cases s <;> decide)
    (fun eq => h ((success _ _).mp eq))).1

theorem dependency (fast : Bool) :
    .publish ∉ (calls fast .dependency).complete ∧
    .commit ∉ (calls fast .dependency).runtime ∧
    (calls fast .dependency).complete ++
      (calls fast .dependency).runtime.dropWhile (· != .complete) ∈ dependencyFailures := by
  cases fast <;> decide

end LinkPatch.Completion
