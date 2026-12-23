import RelrRevisionRollback

/-!
Compute the changed-object decomposition from the ET_REL bytes themselves.
The previous version is always the last accepted revision. The verified
planner falls back to a full source request on an incomplete decomposition.
-/
namespace Relr.Planner
open Elf Revision

/-- Each contributing array occupies a contiguous run of whole words.
Read both shapes independently, so shrinking arrays also retire the tail. -/
def changed (prior : Binding) (j : Job) (v : Proposal) : Except String (List Object) := do
  let old ← Objects.plan 8 prior.inputs
  let fresh ← Objects.plan 8 j.inputs
  let mut objects := []
  for was in prior.inputs, now in j.inputs, key in ["odd","north","east","south","west"] do
    let previous := (old.recipes.zip prior.sites).filter (fun r => r.1.label == key)
    let some first := previous.head? | throw "missing old contribution"
    let ranges := [Range.mk first.2 (previous.length * 8) false]
    let same := was.data == now.data
    let fields := if same then [] else
      ((fresh.recipes.zip v.request.fields).filter (fun r => r.1.label == key)).map Prod.snd
    objects := Object.mk ⟨same,ranges⟩ fields :: objects
  return objects

def choices (b : ByteArray) (d : Dual.Layouts) : Binding → Dual.Plan → List Job → List Mode
  | _, _, [] => []
  | prior, p, j :: js =>
    match propose b d p j with
    | none => .full :: choices b d prior p js
    | some v =>
      let mode := match changed prior j v with
        | .error _ => Mode.full
        | .ok os => Mode.objects os
      if (v.request.report p).ok then
        mode :: choices b d (v.binding j) (v.request.proposal p) js
      else mode :: choices b d prior p js

@[macro_inline] def byObject (b : ByteArray) (inputs : List ByteArray) (s : Start) (js : List Job) : Choice :=
  let modes := choices b s.layout (s.binding inputs) s.plan js
  fun n => modes[n]?.getD .full

def execute (b : ByteArray) (inputs : List ByteArray) (js : List Job)
    (policy : Cold.Policy) (schedule : FileHistory.Scheduler) : Option (ByteArray × List Dual.Report) := do
  let s ← start b inputs
  Revision.execute b inputs js (byObject b inputs s js) policy schedule

/-- The only hypotheses are on the initial file. Neither a proposed
retirement map nor successful reuse nor the next input is trusted. -/
theorem from_objects {b : ByteArray} {inputs : List ByteArray} {s : Start}
    (init : start b inputs = some s) (clear : headers b s.layout)
    (js : List Job) (policy : Cold.Policy) :
    let events := forecast b s.layout s.plan js
    ∃ final e, final.size = b.size ∧
      (∀ schedule, execute b inputs js policy schedule = some (final, reports events)) ∧
      Certified final (active (s.binding inputs) events) e := by
  simpa only [execute,init,Option.bind_eq_bind,Option.bind_some] using
    end_to_end init clear js (byObject b inputs s js) policy

end Relr.Planner
