import DriverTwiceBind

/-! Isolate production correspondence at the ordered global shards, the
regular winner updates and the diagnostic check. No successful program or
assumed rejection is needed. -/
namespace LinkReference.Equivalence.DriverTwiceBind
open CoreLink DriverTwicePair LinkRoutes
open DriverGnuDomain DriverGnuDomain.Clash
open DriverRouteEvidence.Witness (args o1)
open SystemExample (b)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {i : Between} {c : Calls i.types} {fs : Files} {xs : List String}
  {chosen : SystemLink.Choosing}

/-- Project the surviving rows in command order, including empty rows.
A production instance must account for COMDAT filtering and name interning
and show that a reported collision prevents a successful bind. -/
structure Corresponds (c : Calls i.types) (fs : Files) (xs : List String)
    (chosen : SystemLink.Choosing) (project : i.Shards → Rows)
    (observe : i.Winners → String → Walk) : Prop where
  globals : ∀ g, Ideal.shards c fs xs = some g → project g = ordered chosen
  updates : ∀ g w, Ideal.shards c fs xs = some g → Ideal.winners c fs xs = some w →
    observe w = walk false (project g)
  diagnostics : ∀ x inputs us d g w result,
    Ideal.command c fs xs = some (x,inputs) → Ideal.objects c fs xs = some us →
    Ideal.dropped c fs xs = some d → Ideal.shards c fs xs = some g →
    c.bind x us d w = some result →
    clean (project g) (observe w) = true

variable {project : i.Shards → Rows} {observe : i.Winners → String → Walk}

theorem rejected (dup : chosen.Twice) (h : Corresponds c fs xs chosen project observe) :
    Ideal.binding c fs xs = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro result ok
  simp only [Ideal.binding,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨x,inputs⟩,cmd,us,objects,d,dropped,w,wins,bound⟩ := ok
  have made := wins
  simp only [Ideal.winners,cmd,objects,dropped,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.bind_eq_some_iff] at made
  obtain ⟨g,shards,_⟩ := made
  have clear := h.diagnostics _ _ _ _ _ _ _ cmd objects dropped shards bound
  rw [h.updates _ _ shards wins,h.globals _ shards,dirty dup] at clear
  cases clear

theorem refused (dup : chosen.Twice) (h : Corresponds c fs xs chosen project observe) :
    (driven c).link fs xs = none := by
  rw [driven_link]
  apply link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro p ok
  have bound := (known ok).2.2.1
  rw [rejected dup h] at bound
  cases bound

/-- In the direct model the actual shards determine the parsed rows.
Recover the command and objects from their computation. -/
theorem model (shards : Ideal.shards (Model.stages false) fs xs = some (ordered chosen)) :
    Corresponds (i := Model.types) (Model.stages false) fs xs chosen id id := by
  have made := shards
  generalize cmd : Ideal.command (Model.stages false) fs xs = input
  obtain _ | ⟨x,paths⟩ := input
  · simp [Ideal.shards,cmd] at made
  generalize parsed : Ideal.objects (Model.stages false) fs xs = objs
  obtain _ | us := objs
  · simp [Ideal.shards,cmd,parsed] at made
  simp only [Ideal.shards,cmd,parsed,Option.bind_eq_bind] at made
  have same : rows us = ordered chosen := Option.some.inj made
  rw [← same] at shards
  have wins : Ideal.winners (Model.stages false) fs xs = some (walk false (rows us)) := by
    simp only [Ideal.winners,Ideal.dropped,cmd,parsed,shards,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]
    rfl
  constructor
  · intro g hg
    cases shards.symm.trans hg
    exact same
  · intro g w hg hw
    cases shards.symm.trans hg
    cases wins.symm.trans hw
    rfl
  · intro x inputs objs d g w result _ ho _ hg hb
    cases parsed.symm.trans ho
    cases shards.symm.trans hg
    change (if clean (rows us) w then some w else none) = some result at hb
    split at hb
    · assumption
    · cases hb

theorem pairRows : rows [a,b] = ordered choice := by
  unfold ordered DriverAuditRefusal.rows
  rw [retained.1,retained.2]
  rfl

theorem pair : Domain files args ∧ ClashesFor inv files args ∧
    Ideal.shards (Model.stages o1.multiple) files args = some (ordered choice) ∧
    Ideal.binding (Model.stages o1.multiple) files args = none ∧
    (driven (Model.stages o1.multiple)).link files args = none := by
  rw [ordinary.2.2.2.2]
  have shards : Ideal.shards (Model.stages false) files args = some (ordered choice) := by
    have cmd : Ideal.command (Model.stages false) files args = some ((),["a.o","b.o"]) := rfl
    simp only [Ideal.shards,cmd,Model.parsed,Option.bind_eq_bind]
    rw [← pairRows]
    rfl
  exact ⟨member,clashes,shards,rejected twice (model shards),refused twice (model shards)⟩

/-- Keeping the same offers but allowing duplicates, or replacing just
the first definition with the PC32 caller, clears the diagnostic. -/
theorem controls :
    clean (ordered choice) (walk true (ordered choice)) = true ∧
    Domain DriverPositiveExample.PC.files args ∧
    clean (rows [DriverPositiveExample.PC.a,b])
      (walk false (rows [DriverPositiveExample.PC.a,b])) = true := by
  refine ⟨?_,Model.controls.2.1,?_⟩
  · rw [← pairRows,DriverTwicePair.observed]; rfl
  · rw [Model.callerRows]; rfl

#print axioms controls
#print axioms rejected
#print axioms refused
#print axioms model
#print axioms pair
end LinkReference.Equivalence.DriverTwiceBind
