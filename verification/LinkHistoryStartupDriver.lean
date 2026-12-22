import LinkHistoryStartupProofs
import LinkHistoryDynamicRecords

/-! Connect a reconstructed installation to the existing dynamic driver
certificate on the *old* directories. The destination cannot be one of
its inputs, even a runtime-only input. -/
namespace LinkHistoryStartup
open LinkHistoryClients LinkDelta.Dynamic LinkReference.Dynamic
open LinkHistoryDynamic (Invocation Parsed Publication)
open LinkObjects.Observed (Kind Plan)

variable {s t : Directory Request} {r : Request} {k : Kind} {p : Plan}

def change (r : Request) (k : Kind) (p : Plan) : Change Request := ⟨recipe r,k,p⟩

private theorem frame (distinct : r.dst ∉ (recipe r).keys) (fs : Files) (b : ByteArray) :
    (recipe r).scope (install fs r.dst b) = (recipe r).scope fs := by
  funext i
  by_cases same : i = r.dst
  · simp [Recipe.scope,same,distinct]
  · simp [Recipe.scope,install,same]

private theorem success {old b} (h : LinkObjects.Observed.Produced old k p b) : k.success := by
  cases h with
  | full prod => rcases prod with rfl|rfl <;> rfl
  | hit | patch | replace => rfl

theorem publication (ok : Consistent policy s) (distinct : r.dst ∉ (recipe r).keys)
    (staged : candidate policy true s (change r k p) = .ok t) :
    ∃ x : Live t r, ∃ pub : Publication s.files r .scope k p x.b, x.a = pub.agree.reference := by
  obtain ⟨valid,a,b,rfl,produced,_⟩ := installed ok staged
  obtain ⟨x⟩ := live valid (r := r) List.mem_cons_self
  have prev : x.b = b := by
    have h := x.right
    simpa [put,install,change,recipe,eq_comm] using h
  have built : r.job s.files.reference = .ok x.checked.job := by
    rw [← prepare,← frame distinct _ a,prepare]
    exact x.checked.first
  have used : r.select s.files.native = .ok x.checked.inputs := by
    rw [← selection,← frame distinct _ b,selection]
    exact x.checked.second
  exact ⟨x,⟨_,_,built,used,success produced,by rw [prev]; exact produced,x.checked.pair⟩,x.checked.file⟩

/-- The sparse and observed writers consume their respective predecessors.
The same native file whose stores were replayed is the root of the
constructor and entry execution, and agrees with the full fresh link. -/
theorem repaired (ok : Consistent policy s) (distinct : r.dst ∉ (recipe r).keys)
    (staged : candidate policy true s (change r k p) = .ok t)
    (fast : k.warm) (pie : r.interp.isSome) :
    ∃ x : Live t r, ∃ prev ws, ∃ patch : LinkDelta.Patch,
      s.files.native r.dst = some prev ∧
      Relr.ByteStore.batch (LinkDelta.resize prev x.b.size) ws = some x.b ∧
      patch.run ((s.files.reference r.dst).getD ByteArray.empty) = some x.a ∧
      rebuild s.files.reference r.edit = .ok x.a ∧
      ∃ trace status, Equivalent x.checked.pair.toAgreement trace status := by
  obtain ⟨x,pub,eq⟩ := publication ok distinct staged
  obtain ⟨prev,ws,patch,prior,wrote,_,extra,_⟩ := pub.both fast
  exact ⟨x,prev,ws,patch,prior,wrote,by rw [eq]; exact extra,
    by rw [eq]; exact pub.result,(x.runs pie).2.2.2⟩

/-- The producer evidence identifies the original invocation, argv,
raw input snapshots, cache route and ordered driver log, including
the cases where the fast producer never expanded the objects. -/
theorem record {v : Invocation} {raw route log}
    (d : Parsed s.files v raw route log) (ok : Consistent policy s)
    (distinct : d.request.dst ∉ (recipe d.request).keys)
    (staged : candidate policy true s (change d.request d.kind p) = .ok t) :
    ∃ x : Live t d.request, Nonempty (LinkHistoryDynamic.Checked s.files
      ⟨v,route,log,raw,.scope,.published p x.b⟩) := by
  obtain ⟨x,pub,_⟩ := publication ok distinct staged
  let sample : LinkHistoryDynamic.Sample :=
    ⟨d.request,.scope,d.kind,LinkHistoryDynamic.events d.kind,.published p x.b⟩
  exact ⟨x,⟨⟨sample,d.parsed,d.current,d.files,d.producer,d.trace,rfl,rfl,
    .publication rfl pub⟩⟩⟩

run_cmd do
  for name in [``publication,``repaired,``record] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryStartup
