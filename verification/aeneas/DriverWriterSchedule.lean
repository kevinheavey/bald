import DriverWriterInstall
import DriverWriterApartStripped

/-! Static stripped ld.bfd path. The blocks returned to the copy loop
already contain their relocations. Replaying the edits here would change
the worker history even when the resulting bytes were identical. -/
namespace LinkReference.Equivalence.DriverWriterSchedule
open LinkRoutes DriverProductionObserve WriterShortcut DriverEmptyDynamic
open DriverWriters DriverStaticSchedule DriverWriterInstall DriverWriterApart
open DriverStoreBounds (Share)

variable {E G P R U L : Type} {T : Types} {D F S : Type}

def copies (ps : Pieces) : List Share := ps.map fun q => ⟨q.1,q.2,[]⟩

theorem trace (ps : Pieces) : (copies ps).flatMap Share.trace = stores ps := by
  simp [copies,Share.trace,stores,List.flatMap_map]

def pending (ps : Pieces) (dir : DriverTablesReturn.Directory) (front : List UInt8) :
    List Stores := [stores ps,[],[],stores dir.pieces,DriverWriters.emit 0 front]

variable {c : Calls T} {x : T.Settings} {us : List T.Object}

/-- Establish both the exact ordered work and the absence of conflicts
between workers. Overlap within the copy loop is allowed. -/
theorem queues {b : T.Binding} {f : T.Shape} {addr : T.Addresses}
    (jobs : Writers c x us b f addr) (v : Input E)
    (dir : DriverTablesReturn.Directory) (front : List UInt8)
    (reserved : front.length ≤ v.cut) (placed : Plan.Inside front.length v.cut v.pieces)
    (made : v.directory = .ok dir) (room : dir.Room v.cut jobs.size)
    (blocks : c.contents x us b (c.sections f) addr = some ⟨stores v.pieces,[]⟩)
    (query : c.tables x us b (c.sections f) addr = DriverTablesReturn.trace v.directory)
    (records : c.headers x us b (c.sections f) addr = some (DriverWriters.emit 0 front))
    (dyn : jobs.two = []) (eh : jobs.three = []) :
    queue jobs = pending v.pieces dir front ∧ LinkRoutes.Apart (queue jobs) := by
  have s : Stripped jobs (job v) v.directory := by
    refine ⟨front.length,front,copies v.pieces,[],reserved,?_,?_,?_,?_,?_,query,?_⟩
    · change Plan.Inside front.length v.cut _
      simpa [copies,List.map_map,Function.comp_def] using placed
    · intro j mem
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨q.2,rfl⟩
    · intro q mem
      contradiction
    · intro d ok
      cases made.symm.trans ok
      exact room.start
    · rw [trace]
      exact blocks
    · simpa using records
  have four : jobs.four = stores dir.pieces := by
    apply Option.some.inj
    rw [← jobs.tables,query,made]
    simp [DriverTablesReturn.trace,Except.toOption,guard,room.apart]
  refine ⟨?_,s.queueApart dyn eh⟩
  rw [queue,Option.some.inj (jobs.contents.symm.trans blocks),dyn,eh,four,
    Option.some.inj (jobs.headers.symm.trans records)]
  simp [pending]

variable {p : DriverProductionObserve.Prepared c x us} {a : R} {d : U}
  {A B I Z M : Type} {src : DriverTypedHeader.Source B I Z M}
  {last : List Z} {seg : Z → DriverHeaderReturn.Segment} {e : DriverHeaderReturn.Extra}
  {arch : A} {fields : DriverTypedHeader.Fields A B I Z M} {call : Option (Nat × List Z)}

/-- Use the assigned layout and the same five jobs throughout. The
schedule supplies completion and dispatch accounting, with no constraint
on its result other than the actual applyJobs return. -/
theorem result (r : Sites T E G P R U L) (v : L → Input E) (m : L → Fields D F S)
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (native : L) (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (frame : DriverEmptyUnwind.FrameSite plan (m native))
    (empty : frame.size = 0) (miss : frame.referenced = some false)
    (info : (m native).info = none) (iplt : (m native).ifunc_sections = none)
    (interp : (m native).interp_phdr = none)
    (capacity : Nat) (touches : List Nat) (covers : jobs.size ≤ capacity)
    (touch : ∀ i ∈ touches, i < capacity)
    (mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches)
    (schedule : Schedule (queue jobs) (capture (m native) (job (v native))) (zeros jobs.size))
    (placed : Plan.Inside 288 (v native).cut (v native).pieces)
    (blocks : c.contents x us (r.binding a) (c.sections plan.frames) plan.addresses =
      some ⟨stores (v native).pieces,[]⟩)
    (dir : DriverTablesReturn.Directory) (made : (v native).directory = .ok dir)
    (query : c.tables x us (r.binding a) (c.sections plan.frames) plan.addresses =
      DriverTablesReturn.trace (v native).directory)
    (room : dir.Room (v native).cut jobs.size)
    (pc : DriverHeaderReturn.Pc src last seg e)
    (pages : call = some (4096,last)) (joined : DriverHeaderTransport.Joined src arch call fields)
    (installed : (v native).header = DriverHeaderReturn.run (v native).bad e seg fields)
    (reserved : 288 ≤ (v native).cut)
    (offset : e.shoff.toNat = dir.shoff) (rows : dir.rows.size = 64 * e.shnum.toNat)
    (records : c.headers x us (r.binding a) (c.sections plan.frames) plan.addresses =
      some (DriverWriters.emit 0 (DriverHeaderReturn.encodePc (directoryExtra e dir) 62 4 4096
        (last.map seg)).front))
    (noId : r.emit native = (sites r v).buffer native)
    (identify : ∀ image, c.identify x image = some image) :
    queue jobs = pending (v native).pieces dir
      (DriverHeaderReturn.encodePc (directoryExtra e dir) 62 4 4096 (last.map seg)).front ∧
    LinkRoutes.Apart (queue jobs) ∧ schedule.result = jobs.image ∧
    r.checked d = .ok schedule.result := by
  let ev := evidence (p := p) (a := a) (d := d) r v m binding objects plan native
    checked assigned frames addresses jobs frame empty miss info iplt interp capacity touches
    covers touch mapped schedule (fun q mem => (placed q mem).2) blocks dir made query room
    pc pages joined installed reserved offset rows records noId identify
  let h := DriverHeaderReturn.encodePc (directoryExtra e dir) 62 4 4096 (last.map seg)
  have len : h.front.length = 288 := by
    rw [DriverHeaderReturn.length,List.length_map,pc.three]
  obtain ⟨same,apart⟩ := queues jobs (v native) dir h.front (by rw [len]; exact reserved)
    (by rw [len]; exact placed) made room blocks query records ev.output.staticImage ev.output.noFrames
  have bytes : schedule.result = jobs.image := ev.result apart
  exact ⟨same,apart,bytes,bytes.symm ▸ (show r.checked d = .ok jobs.image from ev.output.result)⟩

#print axioms trace
#print axioms queues
#print axioms result
end LinkReference.Equivalence.DriverWriterSchedule
