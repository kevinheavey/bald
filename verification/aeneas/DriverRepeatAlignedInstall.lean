import DriverRepeatAlignedNative
import DriverRepeatInstall

/-! Supply the pre-bind snapshot from both indexed table reads. The
remaining equations concern the materializer, fork and drain. -/
namespace LinkReference.Equivalence.DriverRepeatAligned
open DriverProductionRoot DriverProductionObserve DriverRepeatInstall
open DriverRepeatShard DriverRepeatRefusal DriverDrainExtract
open LinkRoutes (Types Calls)

variable {σ N H B K X C ε G P R D L : Type} [bald_output_apply_types.Foreign σ]
  {T : Types} {r : Native T ε G P R D L} {g : G} {pop : P} {f : Front T} {t : Calls T}
  {m : Merge T (ResolveError C) (ShardOut C) ε}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}
  {fs : CoreLink.Files} {raw : Inputs T.Object} {view : T.Object → BaldStage.Parsed σ}

def snapshot (disk : DriverScopeDisk.Reads fs .repeated)
    (cmd : f.command fs DriverFreshExits.argv = some (r.settings g,paths))
    (opened : expand f fs (r.settings g) paths = some raw)
    (tables : Tables f (r.settings g) view)
    (loaded : r.objects pop = raw.map Raw.object)
    (w : Routing N H B K X C (symbols r pop (native view).project))
    (globals : (r.globals pop).toOption = t.globals (r.settings g) (r.objects pop))
    (comdat : (r.comdat pop).toOption = t.comdat (r.settings g) (r.objects pop))
    (classify : (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) p.dropped)
    (winners : r.winners pop = p.winners)
    (errors : m.errors = ShardOut.errors)
    (collected : m.shards p.winners =
      (resolve_mid_exclusions (none : Option Unit) w.drain.empty w.drain.limit
        w.drain.text w.join.rows).1.shard_out) :
    Snapshot m r g pop f t p fs (native view).project w where
  bytes u := BaldStage.bytesOf (view u).file.data
  reads := buffers disk opened tables cmd
  raw := raw
  opened := opened
  loaded := loaded
  aligned := nativeAligned disk opened tables
  globals := globals
  comdat := comdat
  classify := classify
  winners := winners
  errors := errors
  collected := collected

#print axioms snapshot
end LinkReference.Equivalence.DriverRepeatAligned
