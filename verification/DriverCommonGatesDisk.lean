import DriverCommonGatesPilot
import DriverComdatPrepPilot

/-! Derive the native COMDAT return used by execution and trace on
all three stripped pairs. Only the loaded occurrences need the header
projection. The two deduplicators can have different slow paths. -/
namespace LinkReference.Equivalence.DriverCommonGates
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry paths)
open DriverProductionRoot (between Front calls Inputs Raw expand)
open DriverScopeJoin (Caller)
open DriverKeptGate (Carrier View observe)
open DriverGatePair (Work leaves joined)
open DriverFreshExits (argv)
open DriverComdatPrep (Transfer Branches Plain dedup fast readFirst cleanPair)
open DriverScopeDisk (objectA)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε A M V G P R D L O : Type}
  {r : Native T ε G P R D L} {j : Work (between T).types ε P R D O}
  {f : Front T} {t : Calls T} {g : G} {pop : P}
  {k : Carrier A M R} {slice : T.Dropped → M} {plan : Plan T ε A}
  {q : DriverComdatPrep.Projection T ε} {v : View M V}
  {u : Caller (T := T) (joined (observe v k r) j)} {fs : CoreLink.Files}
  {batch : Inputs T.Object} {bytes : T.Object → ByteArray}
  {kind : DriverUnifiedScope.InputKind}
  {p : DriverProductionObserve.Prepared (calls f (pilotTable q t plan k slice r.binding))
    (r.settings g) (r.objects pop)}

theorem diskReady
    (entry : Entry {joined (observe v k r) j with run := u.run, expanded := u.expanded fs}
      fs argv g pop)
    (reads : DriverScopeDisk.Reads fs kind)
    (workers : DriverProductionObserve.Reads f fs (r.settings g) bytes)
    (opened : expand f fs (r.settings g) paths = some batch)
    (files : r.objects pop = batch.map Raw.object)
    (transfer : Transfer q r fs bytes) (native : Branches T.Object ε)
    (comdat : r.comdat pop = (dedup q.header native (r.objects pop)).map q.pack)
    (before : j.before pop = .ok ())
    (globals : r.globals pop = .ok p.shards)
    (options : j.options pop p.dropped p.shards = .ok ())
    (winners : r.winners pop = p.winners)
    (classify : r.classify pop = .ok p.classes)
    (preCore : j.preCore pop p.classes = .ok ()) :
    DriverFinishGate.Ready r (leaves r j) pop p := by
  obtain ⟨a,b,ha,hb,pair⟩ := DriverProductionObserve.batch workers reads.readA reads.readB
  have objs : r.objects pop = [a,b] := by rw [files,Option.some.inj (opened.symm.trans pair)]; rfl
  have copy := transfer g entry.opened pop entry.loaded
  rw [objs] at copy
  have plain : ∀ y ∈ [a,b], Plain (q.header y) := by
    intro y mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst y
      exact (copy _ mem "a.o" (objectA kind) (by rw [ha,readFirst])).plain (cleanPair kind).1
    · have eq := List.mem_singleton.mp tail
      subst y
      exact (copy _ mem "b.o" SystemExample.b (by rw [hb,SystemExample.read_b])).plain
        (cleanPair kind).2
  refine ⟨before,?_,globals,options,winners,classify,preCore⟩
  have drop : (dedup q.header (q.branches (r.settings g)) (r.objects pop)).toOption.map q.pack =
      some p.dropped := p.comdat
  conv at drop => lhs; rw [objs,fast _ plain]
  conv => lhs; rw [comdat,objs,fast _ plain]
  rw [← Option.some.inj drop]
  rfl

#print axioms diskReady
end LinkReference.Equivalence.DriverCommonGates
