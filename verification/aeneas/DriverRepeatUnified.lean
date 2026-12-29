import DriverRepeatAlignedInstall
import DriverRepeatCollectedNative

/-! The repeated arm of stripped ld.bfd. Both projections use the same
population and the collection is observed at the native winner. No bind
or finish result is needed to construct the snapshot. -/
namespace LinkReference.Equivalence.DriverRepeatUnified
open Aeneas.Std
open DriverProductionRoot DriverProductionObserve DriverRepeatRefusal DriverRepeatShard
open DriverRepeatInstall (Routing Snapshot)
open DriverRepeatCollected (Item Field workers merge)
open DriverScopeJoin (Caller Execution)
open DriverFreshExits (argv)
open LinkRoutes (Types Calls)
open bald_resolve_shard_state.bald_args_diagnostics (ResolveErrorKind)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {σ τ ρ N H B K X ε G P R D L A : Type} [bald_output_apply_types.Foreign σ]
  [bald_resolve_walk.Foreign τ] [bald_resolve_shard_state.Foreign ρ]
  {inputs : bald_resolve_walk.Inputs (σ := τ)}
  {T : Types} {r : Native T ε G P R D L} {g : G} {pop : P} {f : Front T} {t : Calls T}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}
  {fs : CoreLink.Files}

abbrev Error := DriverDrainExtract.ResolveError ResolveErrorKind

/-- Identify a returned row by the scheduled triple, then keep its index
through the strict drain. No injectivity assumption on reporters. -/
theorem paired {j : Join N H B Field} {i : Nat} (q : Site j i)
    (d : DriverRepeatInstall.Drain) {before after : List Field}
    (raw : before = j.rows)
    (strict : after = (DriverDrainExtract.resolve_mid_exclusions (none : Option Unit)
      d.empty d.limit d.text j.rows).1.shard_out) :
    before[i]? = some (q.shard j) ∧
    after[i]? = some (enrich d.empty d.limit d.text i (q.shard j)) := by
  rw [raw,strict,ordered,List.getElem?_mapIdx,found j q]
  exact ⟨rfl,rfl⟩

/-- The remaining caller equations. The workers use the route's own
three ordered columns, including the section region at each index. -/
structure Source (σ ρ N H B K X : Type) [bald_output_apply_types.Foreign σ]
    [bald_resolve_shard_state.Foreign ρ] (inputs : bald_resolve_walk.Inputs (σ := τ))
    (r : Native T ε G P R D L) (g : G) (pop : P) (f : Front T) (t : Calls T)
    (p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop))
    (fs : CoreLink.Files) where
  raw : Inputs T.Object
  view : T.Object → BaldStage.Parsed σ
  command : f.command fs argv = some (r.settings g,paths)
  opened : expand f fs (r.settings g) paths = some raw
  reading : BaldStage.SameReading (raw.map fun u => view u.object) (raw.map Raw.bytes)
  loaded : r.objects pop = raw.map Raw.object
  globals : (r.globals pop).toOption = t.globals (r.settings g) (r.objects pop)
  comdat : (r.comdat pop).toOption = t.comdat (r.settings g) (r.objects pop)
  classify : (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) p.dropped
  winners : r.winners pop = p.winners
  route : Routing N H B K X ResolveErrorKind
    (symbols r pop (DriverRepeatAligned.native view).project)
  jobs : Item N H B → DriverProductionDuplicate.Drain.Job inputs ρ
  numbers : alloc.vec.Vec N
  numbered : route.join.numbers = numbers.val
  publish : ∀ i x, route.join.publish i x =
    (workers jobs numbers route.join.regions route.join.sections).publish i x
  config : T.Winners → DriverRepeatInstall.Drain
  vectors : T.Winners → alloc.vec.Vec (DriverRepeatCollected.Row ρ)
  policy : config (r.winners pop) = route.drain
  returned : DriverProductionDuplicate.Drain.Collected jobs
    (DriverProductionDuplicate.Drain.work numbers route.join.regions route.join.sections)
    (vectors (r.winners pop))

namespace Source
variable (s : Source σ ρ N H B K X inputs r g pop f t p fs)
  (m : Merge T Error Field ε)

def installed := merge m s.config s.vectors

theorem join_eq : s.route.join =
    workers s.jobs s.numbers s.route.join.regions s.route.join.sections := by
  exact congrArg₂ (fun ns pub => Join.mk ns s.route.join.regions s.route.join.sections pub)
    s.numbered (funext fun i => funext (s.publish i))

theorem collected : (s.installed m).shards p.winners =
    (DriverDrainExtract.resolve_mid_exclusions (none : Option Unit) s.route.drain.empty
      s.route.drain.limit s.route.drain.text s.route.join.rows).1.shard_out := by
  change DriverRepeatCollected.drained (s.config p.winners) (s.vectors p.winners) = _
  rw [← s.winners,s.policy,s.join_eq]
  exact DriverRepeatCollected.collected s.jobs s.numbers _ _ s.route.drain s.returned

def snapshot (disk : DriverScopeDisk.Reads fs .repeated) :
    Snapshot (s.installed m) r g pop f t p fs (DriverRepeatAligned.native s.view).project s.route :=
  DriverRepeatAligned.snapshot disk s.command s.opened
    (DriverRepeatAligned.ofReading disk s.opened s.reading) s.loaded s.route
    s.globals s.comdat s.classify s.winners rfl (s.collected m)

/-- Equality of the records, including the buffer function and the
ordered raw batch. The remaining fields are proofs of the same facts. -/
theorem compatible (disk : DriverScopeDisk.Reads fs .repeated) :
    let tables := DriverRepeatAligned.ofReading disk s.opened s.reading
    s.snapshot m disk =
      DriverRepeatCollected.snapshot s.jobs s.numbers s.route.join.regions s.route.join.sections
        m s.config s.vectors s.route s.join_eq (s.winners ▸ s.policy) (s.winners ▸ s.returned)
        (fun u => BaldStage.bytesOf (s.view u).file.data)
        (DriverRepeatAligned.buffers disk s.opened tables s.command) s.raw s.opened s.loaded
        (DriverRepeatAligned.nativeAligned disk s.opened tables)
        s.globals s.comdat s.classify s.winners := by
  rfl

/-- Recover the same indexed worker before enrichment and after it.
Neither a search by message nor equality of two shard values identifies
a worker when multiple reporters have identical output. -/
theorem indexed (disk : DriverScopeDisk.Reads fs .repeated) :
    ∃ q : Site s.route.join s.route.index, ∃ id,
      (s.route.view _ q).lookup (s.route.key "f") = some id ∧
      Member (s.route.view _ q) id 0 1 ∧ Member (s.route.view _ q) id 1 1 ∧
      ((s.vectors (r.winners pop)).val.map DriverRepeatCollected.projectRow)[s.route.index]? =
        some (q.shard s.route.join) ∧
      ((s.installed m).shards (r.winners pop))[s.route.index]? =
        some (enrich s.route.drain.empty s.route.drain.limit s.route.drain.text s.route.index
          (q.shard s.route.join)) := by
  obtain ⟨_,_,q,id,_,lookup,left,right⟩ := DriverRepeatInstall.install disk (s.snapshot m disk)
  refine ⟨q,id,lookup,left,right,?_⟩
  have rows := DriverRepeatCollected.raw s.jobs s.numbers _ _ s.returned
  rw [← s.join_eq] at rows
  apply paired q s.route.drain rows
  rw [s.winners]
  exact s.collected m

open DriverProductionDuplicate

/-- At a reached site retain the full native frame, replacing just its
reporter with the one returned by the translated walk. -/
def Published (q : Site s.route.join s.route.index) : Prop :=
  let j := s.jobs (s.route.index,((q.n,q.g),q.b))
  ∃ out, bald_resolve_walk.walk_shard j.inst j.hears inputs j.t j.sections j.notes j.r =
      .ok out ∧
    (s.vectors (r.winners pop)).val[s.route.index]? =
      some {j.frame with errors := j.vector out.2.2.2}

theorem published (q : Site s.route.join s.route.index) : s.Published q := by
  have pos : s.numbers.val[s.route.index]? = some q.n := by
    rw [← s.numbered]
    exact q.numbered
  exact Drain.collected_at s.returned (Drain.work_index pos q.region q.section_)

variable (a : Source σ ρ N H B K X inputs r g pop f t p (DriverUnifiedScope.snapshot .repeated))

/-- The caller receives the payload from this precise worker. The display
limit can truncate the rendered text, so retain the full sent list. -/
theorem sample {u : Caller r} (d : DriverRepeatRender.Report Field Error A ε)
    (clean : Unit → Except ε R)
    (bind : r.bind pop = d.bind ((a.installed m).shards (r.winners pop))
      (a.installed m).errors clean)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop))
    (entry : Entry {r with run := u.run, expanded := u.expanded (DriverUnifiedScope.snapshot .repeated)}
      (DriverUnifiedScope.snapshot .repeated) argv g pop) :
    ∃ e : Execution u f ((a.installed m).table t) (DriverUnifiedScope.snapshot .repeated),
      e.Local .repeated ∧ e.g = g ∧ e.pop = pop ∧
      ∃ q : Site a.route.join a.route.index, ∃ id shard sent,
        (a.route.view _ q).lookup (a.route.key "f") = some id ∧
        Member (a.route.view _ q) id 0 1 ∧ Member (a.route.view _ q) id 1 1 ∧
        a.Published q ∧
        ((a.vectors (r.winners pop)).val.map DriverRepeatCollected.projectRow)[a.route.index]? =
          some (q.shard a.route.join) ∧
        ((a.installed m).shards (r.winners pop))[a.route.index]? = some shard ∧
        shard = enrich a.route.drain.empty a.route.drain.limit a.route.drain.text a.route.index
          (q.shard a.route.join) ∧
        d.enrich shard (a.route.format ⟨1,1,false⟩ false) ∈ sent ∧
        r.bind pop = .error (d.render sent false) ∧
        r.finish pop = .error (d.render sent false) ∧
        u.run (DriverUnifiedScope.snapshot .repeated) argv = .error (d.render sent false) := by
  have disk := DriverScopeDisk.original .repeated
  obtain ⟨q,id,lookup,left,right,before,after⟩ := a.indexed m disk
  obtain ⟨e,localRun,group,population,shard,sent,pos,mem,err,done,run⟩ :=
    DriverRepeatInstall.sample (u := u) (a.snapshot m disk) d clean bind finish entry
  exact ⟨e,localRun,group,population,q,id,shard,sent,lookup,left,right,a.published q,before,pos,
    Option.some.inj (pos.symm.trans after),mem,err,done,run⟩

#print axioms paired
#print axioms join_eq
#print axioms collected
#print axioms snapshot
#print axioms compatible
#print axioms indexed
#print axioms published
#print axioms sample
end Source
end LinkReference.Equivalence.DriverRepeatUnified
