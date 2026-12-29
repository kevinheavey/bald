import DriverPairTrace

namespace LinkReference.Equivalence.DriverPairTrace
open DriverHeaderReturn DriverHeaderTransport DriverImageTrace
open DriverPositiveExample SystemLink.Meaning
open DriverProductionObserve DriverStaticSchedule DriverScopeJoin
open DriverProductionRoot (Front calls)
open DriverFreshExits (argv)

variable {T : LinkRoutes.Types} {ε G P R U L D F H Par J V : Type}
  {r : Native T ε G P R U L} {u : Caller r} {f : Front T} {t : LinkRoutes.Calls T}
  {fs : CoreLink.Files} {exec : Execution u f t fs} {a : R} {d : U}
  {capture : L → DriverEmptyDynamic.Capture D F H Par J ε V}
  {job : L → BufferChain.Job ε} {produce : L → Except ε DriverTablesReturn.Directory}
  {A S I Z M : Type} {src : DriverTypedHeader.Source S I Z M}
  {arch : A} {call : Option (Nat × List Z)} {last : List Z} {err : ε}
  {place : T.Addresses → DriverImageOpen.Placement}
  {header : L → DriverTypedHeader.Fields A S I Z M} {more : L → Extra} {seg : Z → Segment}

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The header callback runs after the table callback on the assigned
layout. Recover its successful return from the schedule evidence, then
use the stripped job boundaries to move both readers to the barrier. -/
theorem scheduled (e : Evidence r exec.prep a d capture)
    (split : DriverWriterApart.Stripped e.jobs (job e.native) (produce e.native))
    (pages : call = some (4096,last)) (joined : Joined src arch call (header e.native))
    (installed : r.headers e.native = run err (more e.native) seg (header e.native))
    (addr : DriverImageOpen.Pc.Assigned (place (r.addresses e.native)) (more e.native)
      (last.map seg) e.jobs.size)
    (g : Geometry (place e.plan.addresses)) :
    Read (place e.plan.addresses) e.schedule.result (last.map seg) := by
  rw [DriverWriterApart.stripped e split]
  obtain ⟨_,_,_,_,ok⟩ := DriverImageHeaders.atCall e.output
  change r.headers e.native _ = .ok e.jobs.image at ok
  rw [installed] at ok
  have h := returned pages joined ok
  have native := addr
  rw [e.addresses] at native
  have pc := policy g native.loads pages joined ok
  have trace : DriverImageOpen.Pc.Trace (e := exec) e.output place header more seg :=
    ⟨src,arch,call,last,err,pc,pages,joined,installed,addr⟩
  refine ⟨h,trace.finalBytes,placement g native.loads h,?_,g,native.sites⟩
  obtain ⟨first,mid,tail,rest,flen,mlen,_,bytes⟩ := h.bytes
  obtain ⟨_,_,count⟩ := DriverNoUnwindHeader.locator (b := e.jobs.image) first mid
    (tail ++ (rows (last.map seg)).flatMap DriverReadPages.encoded ++ rest)
    flen mlen (by simpa only [List.append_assoc] using bytes) h.plan.small
  simpa [rows,pc.three] using count

/-- The residual fields see precisely the same ordered rows, including
flags, physical addresses and the final stack entry. -/
theorem caller (bound : r.bind exec.pop = .ok a) (diag : r.diagnose exec.pop a = .ok d)
    (e : Evidence r exec.prep a d capture)
    (split : DriverWriterApart.Stripped e.jobs (job e.native) (produce e.native))
    (pages : call = some (4096,last)) (joined : Joined src arch call (header e.native))
    (installed : r.headers e.native = run err (more e.native) seg (header e.native))
    (addr : DriverImageOpen.Pc.Assigned (place (r.addresses e.native)) (more e.native)
      (last.map seg) e.jobs.size)
    (g : Geometry (place e.plan.addresses))
    (extra : List Section) (w : SystemLink.Meaning.Places) (point : Nat)
    (allowed : PC.program.allows extra = true) (empty : w.startup = some (point,point))
    (count : w.count = 0)
    (rest : ∀ file, File.open e.schedule.result w.startup = .ok file →
      DriverReadPages.Readback file.view (rows (last.map seg)) →
      Remaining ⟨PC.program.grown extra,w,file⟩) :
    exec.Local .caller ∧ u.run fs argv = .ok e.schedule.result ∧
      LinkRoutes.Stage.link (calls f t) fs argv = some e.schedule.result ∧
      Shows PC.program e.schedule.result := by
  have h := scheduled (exec := exec) e split pages joined installed addr g
  have image := h.image extra w point allowed empty count rest
  obtain ⟨native,stage⟩ := DriverWriterApart.image exec bound diag e split
  refine ⟨⟨a,d,bound,diag,e.output,?_⟩,native,stage,image.shows⟩
  change Nonempty (Image e.jobs.image)
  rw [← DriverWriterApart.stripped e split]
  exact ⟨image⟩

#print axioms scheduled
#print axioms caller
end LinkReference.Equivalence.DriverPairTrace
