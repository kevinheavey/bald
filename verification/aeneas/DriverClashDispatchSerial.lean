import ParFold
import DriverClashDispatchFrame
import DriverClashDispatchEffects

/-! Reassemble one serial result from the reached partition. Retain
the row and the result of the worker at every position, even when the
two borrowed slices have length zero. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverClashDispatch
open DriverIndexedClash DriverClashJoin DriverProductionDuplicate DriverNumberedOrigins
open bald_resolve_shard_state (ShardOut)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {ω τ ρ : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]
  (c : Captures ω τ ρ) (ns : Slice DriverBindRegions.Row)
  (t : DriverBindRegions.Trace (DriverIndexedClash.Cell ω))

def job (q : Item ω) := ((setup c).worker ns q).job (strict c.inputs)

def CanVisit (q : Item ω) : Prop :=
  let w := job c ns q
  Available w.inst w.hears (strict c.inputs) (w.t,w.sections,w.notes,w.r)

/-- Only shards with an actual nonempty file interval ask for visit
effects. The empty case relies on the two input array lengths alone. -/
def Active (q : Item ω) : Prop :=
  let index := DriverBindNumbering.index q.1
  let w := job c ns q
  ¬ Empty c.storage index c.inputs.files.val.length →
    Effects c.storage index (base ns q.1) c.exclude (strict c.inputs) w.hears
      (w.t,w.sections,w.notes,w.r)

theorem canVisit (arrays : Arrays c.storage (strict c.inputs)) {q : Item ω}
    (lt : q.1 < 16) (effects : Active c ns q) : CanVisit c ns q :=
  available arrays ((DriverBindNumbering.shard_index lt).trans_lt lt) effects

def collect : Option (alloc.vec.Vec (ShardOut (σ := ρ))) := do
  let xs ← DriverBindNumbering.returned (bald_par.each (fun q => (job c ns q).call) (items ns t).val)
  if h : xs.length ≤ Std.Usize.max then some (.from xs h) else none

/-- One result at each actual argument, before and after the place
suffixes. In particular the raw reporter goes into this index only. -/
def At (v : Collection ρ) (j : Nat) : Prop :=
  ∃ row walk, ns.val[j]? = some row ∧ t.calls[j]? = some walk ∧
    let q : Item ω := (j,((row,walk.globals),walk.sections))
    let w := job c ns q
    (items ns t).val[j]? = some q ∧
    ∃ out, bald_resolve_walk.walk_shard w.inst w.hears (strict c.inputs)
      w.t w.sections w.notes w.r = ok out ∧
    v.v.val[j]? = some { c.rest q with errors := w.vector out.2.2.2 } ∧
    ∃ y, v.rows[j]? = some y ∧
      y.errors.val = ((w.vector out.2.2.2).val.mapIdx fun k e => v.enrich j k e)

variable {c ns t} {s : Nat} {v : Collection ρ}

private theorem sameOk {X : Type} {a b : X} (eq : ok a = ok b) : a = b := by simpa using eq

/-- An empty worker has a row in both lists, with no raw errors and
no errors after the suffix pass. -/
theorem At.emptyErrors {j : Nat} (row : At c ns t v j)
    (arrays : Arrays c.storage (strict c.inputs)) (lt : j < 16)
    (empty : Empty c.storage (DriverBindNumbering.index j) c.inputs.files.val.length) :
    ∃ x y, v.v.val[j]? = some x ∧ v.rows[j]? = some y ∧
      x.errors.val = [] ∧ y.errors.val = [] := by
  obtain ⟨number,walk,_,_,_,out,run,stored,y,found,errors⟩ := row
  let q : Item ω := (j,((number,walk.globals),walk.sections))
  let w := job c ns q
  obtain ⟨u,noChange⟩ := idle arrays ((DriverBindNumbering.shard_index lt).trans_lt lt) empty
    (base ns j) c.exclude w.hears w.t w.sections w.notes w.r
  have same : out = (u,w.sections,w.notes,w.r) :=
    sameOk (run.symm.trans noChange)
  subst out
  refine ⟨_,y,stored,found,?_,?_⟩
  · change (DriverClashesBridge.Production.vector (alloc.vec.Vec.new _)).val = []
    simp [DriverClashesBridge.Production.vector]
  · rw [errors]
    have fresh : (w.vector w.r).val = [] := by
      change (DriverClashesBridge.Production.vector (alloc.vec.Vec.new _)).val = []
      simp [DriverClashesBridge.Production.vector]
    change List.mapIdx _ (w.vector w.r).val = []
    rw [fresh]; rfl

theorem allRows (part : Partition ns t) (size : ns.val.length = 16)
    (serial : Serial ns t (setup c) v s) :
    v.v.val.length = 16 ∧ ∀ j < 16, At c ns t v j := by
  have ran : Drain.Collected (job c ns) (items ns t) v.v := .inl serial.ran
  constructor
  · have eq := (ParFold.each_back serial.ran).length_eq
    exact eq.symm.trans ((length part).trans size)
  intro j lt
  obtain ⟨row,walk,pos,call,hit⟩ := itemAt (j := j) part (lt.trans_eq size.symm)
  obtain ⟨out,run,stored⟩ := Drain.collected_at ran hit
  obtain ⟨y,found,errors,_⟩ := Drain.sent v.empty v.limit v.text ran hit run
  exact ⟨row,walk,pos,call,hit,out,run,stored,y,found,errors⟩

theorem executed (part : Partition ns t) (size : ns.val.length = 16)
    (available : ∀ j < 16, ∀ q, (items ns t).val[j]? = some q → CanVisit c ns q) :
    ∃ v, collect c ns t = some v ∧
      bald_par.each (fun q => (job c ns q).call) (items ns t).val = ok v.val := by
  have done : ∀ q ∈ (items ns t).val,
      let w := job c ns q
      ∃ out, bald_resolve_walk.walk_shard w.inst w.hears (strict c.inputs)
        w.t w.sections w.notes w.r = ok out := by
    intro q mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [length part,size] at lt
    exact Available.walk (available j lt q hit)
  obtain ⟨v,ran,_⟩ := Drain.collect_of_walks (jobs := job c ns) (items := items ns t) done
  refine ⟨v,?_,ran⟩
  unfold collect
  rw [ran]
  change (if h : v.val.length ≤ Std.Usize.max then some (alloc.vec.Vec.from v.val h) else none) = _
  rw [dite_eq_left v.property]
  exact congrArg some (alloc.vec.Vec.ext _ _ (alloc.vec.Vec.from_val ..))

/-- Even a wholly empty set of intervals still runs all sixteen
jobs. This requires neither symbol effects nor a prepared winner. -/
theorem allEmpty (part : Partition ns t) (size : ns.val.length = 16)
    (arrays : Arrays c.storage (strict c.inputs))
    (empty : ∀ j < 16, Empty c.storage (DriverBindNumbering.index j) c.inputs.files.val.length) :
    ∃ v, collect c ns t = some v ∧ v.val.length = 16 ∧
      bald_par.each (fun q => (job c ns q).call) (items ns t).val = ok v.val := by
  have visits : ∀ j < 16, ∀ q, (items ns t).val[j]? = some q → CanVisit c ns q := by
    intro j lt q hit
    have bound := (atIndex part hit).1.trans_lt lt
    exact canVisit c ns arrays bound fun ne => False.elim (ne (empty _ bound))
  obtain ⟨v,got,ran⟩ := executed part size visits
  exact ⟨v,got,(ParFold.each_back ran).length_eq.symm.trans ((length part).trans size),ran⟩

theorem serial (part : Partition ns t) (size : ns.val.length = 16)
    (matched : DriverClashesBridge.Production.view c.receiver.inputs =
      DriverClashesBridge.Walk.view (strict c.inputs))
    (regular : Regular (strict c.inputs) ((setup c).whereAt ns s).walk)
    (available : ∀ j < 16, ∀ q, (items ns t).val[j]? = some q → CanVisit c ns q)
    (suffix : Collection ρ) :
    ∃ v, collect c ns t = some v ∧ Serial ns t (setup c) { suffix with v := v } s := by
  obtain ⟨v,got,ran⟩ := executed part size available
  exact ⟨v,got,ran,fun _ h => slices c part h,fun _ hit => prepared c part size matched regular hit⟩

#print axioms executed
#print axioms allEmpty
#print axioms canVisit
#print axioms At.emptyErrors
#print axioms allRows
#print axioms serial
end LinkReference.Equivalence.DriverClashDispatch
