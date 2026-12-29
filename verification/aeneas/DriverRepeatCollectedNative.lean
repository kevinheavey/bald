import DriverRepeatCollected
import DriverDrainBridgeCollect
import ParFold

/-! From the catalog's serial or Rayon return to Snapshot.collected.
The vector used by the winner is the result of collecting Job.call.
The join on the routing side runs those same jobs on the three inputs. -/
namespace LinkReference.Equivalence.DriverRepeatCollected
open Aeneas Aeneas.Std Result
open DriverProductionDuplicate DriverRepeatShard
open bald_resolve_shard_state.bald_args_diagnostics (ResolveErrorKind)

variable {σ ρ N H B : Type} [bald_resolve_walk.Foreign σ] [bald_resolve_shard_state.Foreign ρ]
  {inputs : bald_resolve_walk.Inputs (σ := σ)}

abbrev Row (ρ : Type) [bald_resolve_shard_state.Foreign ρ] :=
  bald_resolve_shard_state.ShardOut (σ := ρ)

abbrev Field := DriverDrainExtract.ShardOut ResolveErrorKind

def projectRow (s : Row ρ) : Field :=
  ⟨s.errors.val.map fun e => ⟨e.message,e.kind⟩⟩

def returned (j : Drain.Job inputs ρ) : Option (Row ρ) :=
  match j.call.match with
  | .ok s => some s
  | _ => none

variable (jobs : Item N H B → Drain.Job inputs ρ) (numbers : alloc.vec.Vec N)
  (regions : List H) (sections : List B) {v : alloc.vec.Vec (Row ρ)}

def workers := join numbers.val regions sections (returned ∘ jobs) projectRow

/-- The same enumeration works for every cut of the parallel iterator.
In particular the fallback in join is unreachable on this work list. -/
theorem raw (col : Drain.Collected jobs (Drain.work numbers regions sections) v) :
    v.val.map projectRow = (workers jobs numbers regions sections).rows := by
  let items := Drain.work numbers regions sections
  have seq : bald_par.each (fun x => (jobs x).call) items.val = ok v.val := by
    rcases col with h | ⟨par,h⟩
    · exact h
    · exact ParLaws.collect_map (ParLaws.gives_vec par items)
        (BuiltinFn (Item N H B) (Row ρ)) (fun x => (jobs x).call) h
  have normal : ∀ {xs ys}, List.Forall₂ (fun x y => (jobs x).call = ok y) xs ys →
      xs.mapM (returned ∘ jobs) = some ys := by
    intro xs ys pairs
    induction pairs with
    | nil => rfl
    | cons h _ ih =>
      rw [List.mapM_cons,ih]
      simp [returned,h]
  have run := normal (ParFold.each_back seq)
  apply rows
  simpa only [items,Drain.work,alloc.vec.Vec.from_val] using run

/-- Recover the reporter after walk_shard. The previous errors in the
frame do not contribute, even if the returned reporter is empty. -/
theorem worker (col : Drain.Collected jobs (Drain.work numbers regions sections) v)
    {i : Nat} (q : Site (workers jobs numbers regions sections) i) :
    let j := jobs (i,((q.n,q.g),q.b))
    ∃ out, bald_resolve_walk.walk_shard j.inst j.hears inputs j.t j.sections j.notes j.r = ok out ∧
      (q.shard (workers jobs numbers regions sections)).errors =
        (j.vector out.2.2.2).val.map fun e => ⟨e.message,e.kind⟩ := by
  have atWork := Drain.work_index (numbers := numbers) (regions := regions)
    (sections := sections) q.numbered q.region q.section_
  obtain ⟨out,ran,stored⟩ := Drain.collected_at col atWork
  refine ⟨out,ran,?_⟩
  have pos := found _ q
  rw [← raw jobs numbers regions sections col,List.getElem?_map,stored,Option.map_some] at pos
  rw [← Option.some.inj pos]
  rfl

def drained (d : DriverRepeatInstall.Drain) (v : alloc.vec.Vec (Row ρ)) :=
  (Drain.shard_out none d.empty d.limit d.text v.val).map projectRow

theorem collected (d : DriverRepeatInstall.Drain)
    (col : Drain.Collected jobs (Drain.work numbers regions sections) v) :
    drained d v =
      (DriverDrainExtract.resolve_mid_exclusions (none : Option Unit) d.empty d.limit d.text
        (workers jobs numbers regions sections).rows).1.shard_out := by
  rw [← raw jobs numbers regions sections col]
  apply strictRows d projectRow (Drain.count none d.empty d.limit d.text v.val)
  intro i x atX
  obtain ⟨y,pos,eq⟩ := Drain.identity_at d.empty d.limit d.text atX
  refine ⟨y,pos,?_⟩
  simp only [projectRow,eq]
  apply List.ext_getElem?
  intro j
  simp [Option.map_map,Function.comp_def]

/-- No collected vector need be supplied when each scheduled walk
returns. A single vector serves the serial path and every Rayon cut. -/
theorem ofWalks (d : DriverRepeatInstall.Drain)
    (done : ∀ x ∈ (Drain.work numbers regions sections).val,
      let j := jobs x
      ∃ out, bald_resolve_walk.walk_shard j.inst j.hears inputs j.t j.sections j.notes j.r = ok out) :
    let work := Drain.work numbers regions sections
    ∃ v : alloc.vec.Vec (Row ρ),
      bald_par.each (fun x => (jobs x).call) work.val = ok v.val ∧
      (∀ par, Drain.parallelCollect jobs work par = ok v) ∧
      drained d v =
        (DriverDrainExtract.resolve_mid_exclusions (none : Option Unit) d.empty d.limit d.text
          (workers jobs numbers regions sections).rows).1.shard_out := by
  obtain ⟨v,serial,parallel⟩ := Drain.collect_of_walks (jobs := jobs)
    (items := Drain.work numbers regions sections) done
  exact ⟨v,serial,parallel,collected jobs numbers regions sections d (.inl serial)⟩

open DriverRepeatRefusal DriverProductionRoot DriverProductionObserve
open LinkRoutes (Types Calls)
open DriverRepeatInstall (Routing Snapshot)

variable {T : Types} {ε G P R D L K X : Type}
  {r : Native T ε G P R D L} {g : G} {pop : P} {f : Front T} {t : Calls T}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}
  {fs : CoreLink.Files} {project : T.Object → List SystemLink.InputSymbol}
  (m : Merge T (DriverDrainExtract.ResolveError ResolveErrorKind) Field ε)
  (config : T.Winners → DriverRepeatInstall.Drain) (vectors : T.Winners → alloc.vec.Vec (Row ρ))

/-- Install only the two projections read by the merge. The other
arguments, sorter and renderer are unchanged. -/
def merge := { m with shards := fun a => drained (config a) (vectors a),
                       errors := DriverDrainExtract.ShardOut.errors }

def snapshot (w : Routing N H B K X ResolveErrorKind (symbols r pop project))
    (same : w.join = workers jobs numbers regions sections)
    (policy : config p.winners = w.drain)
    (col : Drain.Collected jobs (Drain.work numbers regions sections) (vectors p.winners))
    (bytes : T.Object → ByteArray) (reads : Reads f fs (r.settings g) bytes)
    (batch : Inputs T.Object) (opened : expand f fs (r.settings g) paths = some batch)
    (loaded : r.objects pop = batch.map Raw.object)
    (aligned : ∀ (i : Nat) (u : Raw T.Object) obj, batch[i]? = some u →
      SystemLink.ObjectFile.read u.path u.bytes = .ok obj → project u.object = obj.symbols.toList)
    (globals : (r.globals pop).toOption = t.globals (r.settings g) (r.objects pop))
    (comdat : (r.comdat pop).toOption = t.comdat (r.settings g) (r.objects pop))
    (classify : (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) p.dropped)
    (winners : r.winners pop = p.winners) :
    Snapshot (merge m config vectors) r g pop f t p fs project w where
  bytes
  reads
  raw := batch
  opened
  loaded
  aligned
  globals
  comdat
  classify
  winners
  errors := rfl
  collected := by
    change drained (config p.winners) (vectors p.winners) = _
    rw [same,policy]
    exact collected jobs numbers regions sections w.drain col

#print axioms raw
#print axioms worker
#print axioms collected
#print axioms ofWalks
#print axioms snapshot
end LinkReference.Equivalence.DriverRepeatCollected
