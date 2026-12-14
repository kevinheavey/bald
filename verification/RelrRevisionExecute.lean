import RelrRevisionProof
import RelrRevisionStore
import RelrRevisionLoader
import RelrColdParse

/-!
Run from complete file bytes, raw objects and proposed reservations.
The executable has no successful-link oracle. A fresh link (if available)
is an independent comparison in the conclusion of the theorem.
-/
namespace Relr.Revision
open Elf Mixed FileHistory

def execute (b : ByteArray) (inputs : List ByteArray) (js : List Job) (choice : Choice)
    (policy : Cold.Policy) (schedule : Scheduler) : Option (ByteArray × List Dual.Report) := do
  let s ← start b inputs
  if !headers b s.layout then none else
    let program := build b s.layout choice 0 s.plan js
    Cold.arrayRun s.layout.relr.fields policy schedule 0 b program.edits

structure Certified (b : ByteArray) (r : Binding) (e : Parsed) : Prop where
  parsed : Elf.parse b = .ok e
  source : ∀ bias ops, ops.Perm e.ops →
    Raw.prediction r.inputs = .ok (replay b e r.anchor bias ops r.sites)
  fresh : ∀ other strict view, Raw.inspect other r.inputs strict = .ok view →
    ∀ bias bias' ops ops', ops.Perm e.ops → ops'.Perm view.image.ops →
      replay b e r.anchor bias ops r.sites = Raw.observations other view bias' ops'

variable {b : ByteArray} {inputs : List ByteArray} {s : Start}

theorem execute_eq (init : start b inputs = some s) (clear : headers b s.layout)
    (js : List Job) (choice : Choice) (policy : Cold.Policy) (schedule : Scheduler) :
    execute b inputs js choice policy schedule =
    Cold.run s.layout.relr.fields policy schedule 0 b (build b s.layout choice 0 s.plan js).edits := by
  simp [execute,init,clear,Cold.arrayRun_exact]

/-- Every successful start takes every list of jobs to a finite, parseable
file. One file works for all worker schedules. The event log and selected
revision are independent of the choice of generated or physical edits. -/
theorem end_to_end (init : start b inputs = some s) (clear : headers b s.layout)
    (js : List Job) (choice : Choice) (policy : Cold.Policy) :
    let events := forecast b s.layout s.plan js
    ∃ final e, final.size = b.size ∧
      (∀ schedule, execute b inputs js choice policy schedule = some (final, reports events)) ∧
      Certified final (active (s.binding inputs) events) e := by
  have h := start_sound init
  obtain ⟨q,final,ws,tr,post,correct⟩ := publication init clear js choice policy
  obtain ⟨l,r,read⟩ := Cold.reparse h.parsed h.wide h.length h.segments h.region h.ready h.count
    tr post.result.ready post.count
  refine ⟨final,_,tr.size,fun schedule => (execute_eq init clear js choice policy schedule).trans
    (tr.raw schedule),read,?_,?_⟩
  · intro bias ops perm
    rw [replay_exact, Cold.observed h.segments]
    exact correct.prediction bias ops perm
  · intro other strict view ok bias bias' ops ops' perm perm'
    rw [replay_exact, Cold.observed h.segments]
    exact correct.fresh other strict view ok bias bias' ops ops' perm perm'

/-- Compare two plans, two histories, even two different checkpoints.
This also gives the reverse implication: a change to the prediction
must be observable under every choice of biases and relocation orders. -/
theorem equivalent {c : ByteArray} {r t : Binding} {e f : Parsed}
    (left : Certified b r e) (right : Certified c t f) (bias bias' : Nat)
    {ops ops' : List Action} (one : ops.Perm e.ops) (two : ops'.Perm f.ops) :
    replay b e r.anchor bias ops r.sites = replay c f t.anchor bias' ops' t.sites ↔
      Raw.prediction r.inputs = Raw.prediction t.inputs := by
  rw [left.source bias _ one, right.source bias' _ two]
  simp

/-- Planning a suffix never changes a request already generated.
Use existential suffix rather than assuming any correspondence between
job count and physical edit count. Some jobs never reach a writer. -/
theorem build_append (b : ByteArray) (d : Dual.Layouts) (choice : Choice)
    (n : Nat) (p : Dual.Plan) (xs ys : List Job) :
    ∃ tail, (build b d choice n p (xs ++ ys)).edits =
      (build b d choice n p xs).edits ++ tail := by
  induction xs generalizing n p with
  | nil => exact ⟨_,rfl⟩
  | cons j xs ih =>
    rw [List.cons_append,build,build]
    cases propose b d p j with
    | none => exact ih (n+1) p
    | some v =>
      obtain ⟨tail,eq⟩ := ih (n+1) (Dual.predict d p (patch (choice n) p v.request)).1
      exact ⟨tail,congrArg (patch (choice n) p v.request :: ·) eq⟩

/-- Stop at any source boundary, including one before or after a refusal.
Resume the remaining requests on the intermediate bytes under a fresh
worker schedule. Both files have independent source certificates. -/
theorem restart (init : start b inputs = some s) (clear : headers b s.layout)
    (xs ys : List Job) (choice : Choice) (policy : Cold.Policy) :
    let first := forecast b s.layout s.plan xs
    let all := forecast b s.layout s.plan (xs ++ ys)
    let edits := (build b s.layout choice 0 s.plan xs).edits
    ∃ mid final e f tail,
      (build b s.layout choice 0 s.plan (xs ++ ys)).edits = edits ++ tail ∧
      Certified mid (active (s.binding inputs) first) e ∧
      Certified final (active (s.binding inputs) all) f ∧
      (∀ schedule, execute b inputs xs choice policy schedule = some (mid,reports first)) ∧
      (∀ schedule, Cold.arrayRun s.layout.relr.fields policy schedule edits.length mid tail =
        some (final,(reports all).drop (reports first).length)) ∧
      (∀ schedule, execute b inputs (xs ++ ys) choice policy schedule = some (final,reports all)) := by
  obtain ⟨mid,e,_,prefixRun,pre⟩ := end_to_end init clear xs choice policy
  obtain ⟨final,f,_,whole,post⟩ := end_to_end init clear (xs ++ ys) choice policy
  obtain ⟨tail,eq⟩ := build_append b s.layout choice 0 s.plan xs ys
  refine ⟨mid,final,e,f,tail,eq,pre,post,prefixRun,?_,whole⟩
  intro schedule
  have a := prefixRun schedule
  have z := whole schedule
  rw [execute_eq init clear] at a
  rw [execute_eq init clear,eq,Cold.resume,a] at z
  simp only [Option.bind_eq_bind,Option.some_bind,Nat.zero_add] at z
  rw [Cold.arrayRun_exact]
  generalize res : Cold.run _ _ _ _ _ _ = result at z ⊢
  cases result with
  | none => contradiction
  | some pair =>
    obtain ⟨out,log⟩ := pair
    simp only [Option.some_bind, Option.pure_def,Option.some.injEq,Prod.mk.injEq] at z
    rw [← z.2,z.1,List.drop_left]

end Relr.Revision
