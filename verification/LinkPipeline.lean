import LinkProduction
import LinkDispatch
import LinkTransaction

/-! Composition across the ELF backend and native-runtime call boundary.
Only the discriminants crossing calls are supplied. The controller paths
must come from the reviewed MIR tables. No filesystem effects follow from
control flow alone. -/
namespace LinkObjects.Production
open LinkPlan
namespace Pipeline

/-- External finish_link_expanded can fail. A propagated fast result
instead takes its status from the completed fast attempt. -/
def backendOk (answer : LinkDispatch.Event) (finished : Bool)
    (path : LinkDispatch.Trace) : Prop :=
  match path.getLast? with
  | some .propagate => answer = .success
  | some .finish => finished = true
  | _ => False

structure Calls where
  lazyAttempt : LinkDispatch.Attempt
  replacement : LinkDispatch.Attempt
  verdict : LinkDispatch.Verdict
  mapResult : LinkDispatch.MapResult
  answer : LinkDispatch.Event
  finished : Bool
  backend : LinkDispatch.Trace
  runtime : LinkTransaction.Trace
  complete : LinkTransaction.Trace
  commit : LinkTransaction.Trace
  fast : some answer ∈ LinkDispatch.run lazyAttempt replacement verdict mapResult
  driver : backend ∈ LinkDispatch.driver
  option : LinkDispatch.follows answer backend
  outer : runtime ∈ LinkTransaction.Mir.runtime
  linked : .linked ∈ runtime ↔ backendOk answer finished backend
  completing : .complete ∈ runtime → complete ∈ LinkTransaction.Mir.complete
  completed : .ok ∈ runtime ↔ complete.getLast? = some .success ∧ .complete ∈ runtime
  committing : .commit ∈ runtime → commit ∈ LinkTransaction.Mir.commit
  committed : .accepted ∈ runtime ↔ commit.getLast? = some .success ∧ .commit ∈ runtime

def Calls.reuse (t : Calls) : Bool := t.backend.getLast? == some .propagate

def expanded : LinkDispatch.Trace :=
  [.fast, .none, .expand, .scripts, .implied, .prepare, .ok, .finish]

theorem Calls.producer (t : Calls) (ok : .linked ∈ t.runtime) :
    t.answer = LinkDispatch.policy t.lazyAttempt t.replacement t.verdict t.mapResult ∧
    ((t.answer = .success ∧ t.backend = [.fast,.some,.propagate] ∧ t.reuse = true) ∨
     (t.answer = .decline ∧ t.backend = expanded ∧ t.finished = true ∧ t.reuse = false)) := by
  obtain ⟨policy,paths⟩ := LinkDispatch.dispatch t.driver t.fast t.option
  refine ⟨policy,?_⟩
  have good := t.linked.mp ok
  rcases paths with early | ⟨_,fast⟩ | ⟨decline,full⟩
  · rw [early] at good
    exact False.elim good
  · rw [fast] at good
    exact .inl ⟨good,fast,by rw [Calls.reuse,fast]; rfl⟩
  · have only : ∀ w ∈ LinkDispatch.fallback, w.getLast? = some .failure ∨ w = expanded := by
      decide
    rcases only _ full with failed | done
    · simp [backendOk,failed] at good
    · rw [done] at good
      exact .inr ⟨decline,done,good,by rw [Calls.reuse,done]; rfl⟩

theorem Calls.success (t : Calls) (ok : t.runtime.getLast? = some .success) :
    .linked ∈ t.runtime ∧ .rollback ∉ t.runtime ∧
    .reports ∈ t.complete ∧ .publish ∈ t.complete ∧ .ok ∈ t.complete ∧
    t.commit = [.publish,.ok,.clear,.success] := by
  have shape : ∀ w ∈ LinkTransaction.Mir.runtime, w.getLast? = some .success →
      .linked ∈ w ∧ .rollback ∉ w ∧ .ok ∈ w ∧ .accepted ∈ w := by decide
  obtain ⟨linked,noRollback,complete,commit⟩ := shape _ t.outer ok
  obtain ⟨c,mc⟩ := t.completed.mp complete
  obtain ⟨k,mk⟩ := t.committed.mp commit
  have finished : ∀ w ∈ LinkTransaction.Mir.complete, w.getLast? = some .success →
      .reports ∈ w ∧ .publish ∈ w ∧ .ok ∈ w := by decide
  have cleared : ∀ w ∈ LinkTransaction.Mir.commit, w.getLast? = some .success →
      w = [.publish,.ok,.clear,.success] := by decide
  obtain ⟨reports,pub,passed⟩ := finished _ (t.completing mc) c
  exact ⟨linked,noRollback,reports,pub,passed,cleared _ (t.committing mk) k⟩

/-- Every unsuccessful normal path after entry into the backend case
split requests rollback and abandonment. Early errors are separate.
A successful probe can therefore be followed by rollback. -/
theorem Calls.failure (t : Calls) (started : .earlyError ∉ t.runtime)
    (bad : t.runtime.getLast? ≠ some .success) :
    (.rollback ∈ t.runtime ∧ .abandon ∈ t.runtime ∧ .finish ∉ t.runtime) ∧
    (backendOk t.answer t.finished t.backend →
      t.complete.getLast? ≠ some .success ∨
        (.commit ∈ t.runtime ∧ t.commit = [.publish,.err,.retain,.failure])) := by
  have fail : ∀ w ∈ LinkTransaction.Mir.runtime, .earlyError ∉ w →
      w.getLast? ≠ some .success →
      (.rollback ∈ w ∧ .abandon ∈ w ∧ .finish ∉ w) ∧
      (.linked ∈ w → .complete ∈ w ∧ (.ok ∈ w → .commit ∈ w ∧ .accepted ∉ w)) := by
    decide
  obtain ⟨rollback,linked⟩ := fail _ t.outer started bad
  refine ⟨rollback,fun ok => ?_⟩
  obtain ⟨running,commit⟩ := linked (t.linked.mpr ok)
  by_cases success : t.complete.getLast? = some .success
  · obtain ⟨called,rejected⟩ := commit (t.completed.mpr ⟨success,running⟩)
    have denied : ∀ w ∈ LinkTransaction.Mir.commit, w.getLast? ≠ some .success →
        w = [.publish,.err,.retain,.failure] := by decide
    exact .inr ⟨called,denied _ (t.committing called)
      (fun h => rejected (t.committed.mpr ⟨h,called⟩))⟩
  · exact .inl success

/-- Concrete witnesses for both reconstruction routes in the composition.
These are examples from the tables, independent of any captured link. -/
theorem possible (fast : Bool) :
    ∃ t : Calls, t.reuse = fast ∧ t.runtime.getLast? = some .success := by
  cases fast
  · refine ⟨⟨.absent,.absent,.full,.absent,.decline,true,expanded,
      [.linked,.complete,.ok,.commit,.accepted,.finish,.success],
      [.validate,.reports,.publish,.ok,.success],[.publish,.ok,.clear,.success],
      by decide,by decide,rfl,by decide,?_,by decide,by decide,by decide,by decide⟩,rfl,rfl⟩
    simp [backendOk,expanded]
  · refine ⟨⟨.absent,.absent,.patchOk,.absent,.success,false,[.fast,.some,.propagate],
      [.linked,.complete,.ok,.commit,.accepted,.finish,.success],
      [.validate,.reports,.publish,.ok,.success],[.publish,.ok,.clear,.success],
      by decide,by decide,(by intro h; cases h),by decide,?_,by decide,by decide,by decide,by decide⟩,rfl,rfl⟩
    simp [backendOk]

/-- A successful normal return and a checked snapshot for that invocation.
A fast success enables the repair branch of the reconstruction, including
null and replacement producers. Full expansion instead forces a rebuild.
This does not identify Rust's individual writes with reconstruction writes. -/
theorem certified {v : Invocation} {a : Driver.Approval v} {e : Evidence}
    (c : Checked a e) (t : Calls) (ok : t.runtime.getLast? = some .success)
    (old : State) (extra : Cache) :
    let s := c.job.source
    let rev : Revision := ⟨s,c.proposal,a.file.size,c.proposal,a.file.size,t.reuse,extra⟩
    let result := LinkComdat.stepMir old rev
    (∃ cmd, LinkConfig.parse v.args = .ok cmd ∧ v.inputs cmd = .ok e.report.source) ∧
    t.answer = LinkDispatch.policy t.lazyAttempt t.replacement t.verdict t.mapResult ∧
    ((t.answer = .success ∧ t.backend = [.fast,.some,.propagate] ∧ result.1 = .patch) ∨
     (t.answer = .decline ∧ t.backend = expanded ∧ result.1 = .full)) ∧
    .rollback ∉ t.runtime ∧ .publish ∈ t.complete ∧
    t.commit = [.publish,.ok,.clear,.success] ∧
    Placement.Certified v c.job c.proposal a.file e.cache e.side ∧
    (Certified ⟨e.report.source,.published a.file,[]⟩ ∨
      Certified ⟨e.report.source,.forwarded a.file,[]⟩) ∧
    Correct s result.2.out ∧ (∀ row ∈ result.2.cache, usable s.input row.key row) ∧
    ∀ l n o, rebuild s l n = some o → observations result.2.out = observations o := by
  intro s rev result
  obtain ⟨cmd,parsed,_,_,_,_,inputs⟩ := LinkInputs.exact_source c.inputs
  obtain ⟨linked,rollback,_,pub,_,commit⟩ := t.success ok
  obtain ⟨policy,branch⟩ := t.producer linked
  obtain ⟨physical,_,route,correct,cache,fresh⟩ := c.revision old extra t.reuse
  refine ⟨⟨cmd,parsed,inputs⟩,policy,?_,rollback,pub,commit,c.metadata,physical,correct,cache,fresh⟩
  change result.1 = (if t.reuse then .patch else .full) at route
  rw [route]
  rcases branch with ⟨answer,path,reuse⟩ | ⟨answer,path,_,reuse⟩
  · exact .inl ⟨answer,path,by rw [reuse]; rfl⟩
  · exact .inr ⟨answer,path,by rw [reuse]; rfl⟩

end Pipeline
end LinkObjects.Production
