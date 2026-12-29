import DriverRepeatInstall

/-! The strict guard consumes all errors. Only the indexed conclusion of
DriverRepeatInstall.sample needs the original return order. Compare the
actual merge with the ordered MIR projection *after* location enrichment.
Reordering before enrichment could change the reported text. -/
namespace LinkReference.Equivalence.DriverBreakRepeat
open DriverRepeatRefusal DriverRepeatInstall DriverRepeatShard DriverDrainExtract
open DriverProductionRoot DriverProductionObserve DriverScopeJoin
open LinkRoutes (Types Calls)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {N H B K X C A ε G P R D L : Type} {T : Types}
  {r : Native T ε G P R D L} {pop : P} {g : G} {f : Front T} {t : Calls T}
  {fs : CoreLink.Files} {project : T.Object → List SystemLink.InputSymbol}
  {m : Merge T (ResolveError C) (ShardOut C) ε}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}
  {w : Routing N H B K X C (symbols r pop project)}

/-- Supply Snapshot.collected by construction for the comparison only.
The caller and both bind projections below use the actual merge. -/
def orderedMerge (m : Merge T (ResolveError C) (ShardOut C) ε)
    {syms : Syms} (w : Routing N H B K X C syms) :=
  { m with shards := fun _ =>
      (resolve_mid_exclusions (none : Option Unit) w.drain.empty w.drain.limit
        w.drain.text w.join.rows).1.shard_out }

/-- Coverage permits extra shards and arbitrary order. It does not
require identifying an error or even knowing whether any worker failed. -/
theorem covered (disk : DriverScopeDisk.Reads fs .repeated)
    (s : Snapshot (orderedMerge m w) r g pop f t p fs project w)
    (cover : (orderedMerge m w).shards p.winners ⊆ m.shards p.winners) :
    ∃ h : Handoff m r g pop f t p fs w.format,
      ((orderedMerge m w).shards p.winners)[w.index]? = some h.shard := by
  obtain ⟨h,atIndex,_⟩ := install disk s
  rw [s.winners] at atIndex
  have mem := cover (List.mem_of_getElem? atIndex)
  rw [← s.winners] at mem
  exact ⟨⟨h.raw,h.batch,h.loaded,h.offers,h.rows,h.globals,h.comdat,h.classify,
    h.winners,h.shard,mem,h.start,h.info,h.flags,h.absolute,h.steps⟩,atIndex⟩

/-- Recover the repeated local exit and native failure on the same disk.
Only the comparison vector is indexed. The returned vector may be a
permutation, and the native sort and clean continuation are unrestricted. -/
theorem refuses {u : Caller r} (disk : DriverScopeDisk.Reads fs .repeated)
    (s : Snapshot (orderedMerge m w) r g pop f t p fs project w)
    (cover : (orderedMerge m w).shards p.winners ⊆ m.shards p.winners)
    (d : DriverRepeatRender.Report (ShardOut C) (ResolveError C) A ε)
    (clean : Unit → Except ε R)
    (bind : r.bind pop = d.bind (m.shards (r.winners pop)) m.errors clean)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop))
    (entry : Entry {r with run := u.run, expanded := u.expanded fs}
      fs DriverFreshExits.argv g pop) :
    ∃ e : Execution u f (m.table t) fs, e.Local .repeated ∧
      ∃ shard sent, shard ∈ m.shards (r.winners pop) ∧
        d.enrich shard (w.format ⟨1,1,false⟩ false) ∈ sent ∧
        r.bind pop = .error (d.render sent false) ∧
        r.finish pop = .error (d.render sent false) ∧
        u.run fs DriverFreshExits.argv = .error (d.render sent false) := by
  obtain ⟨h,_⟩ := covered disk s cover
  obtain ⟨e,exit,sent,mem,err,run⟩ :=
    DriverRepeatRender.sample (u := u) disk h d clean bind finish entry s.reads.command
  have group : e.g = g := Except.ok.inj (e.entry.opened.symm.trans entry.opened)
  have loaded : r.load g = .ok e.pop := group ▸ e.entry.loaded
  have population : e.pop = pop := Except.ok.inj (loaded.symm.trans entry.loaded)
  rw [population] at err
  exact ⟨e,exit,h.shard,sent,h.found,mem,err,entry.result.symm.trans run,run⟩

#print axioms covered
#print axioms refuses
end LinkReference.Equivalence.DriverBreakRepeat
