import DriverEmptyDynamic

/-! Feed the schedule at the returned native layout to the success
boundary used by DriverScopeJoin.Execution.image. The remaining calls
and the projection of the captured Layout are caller obligations. -/
namespace LinkReference.Equivalence.DriverEmptyDynamic
open LinkRoutes DriverProductionObserve

variable {T : Types} {ε G P R U L D F S Par I A : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R U L}
  {p : Prepared c x us} {a : R} {d : U}

/-- No assumption on the contents, lengths, bounds or addresses of
the two synthetic jobs. Use the actual input slice of write_sections,
which can be a prefix of the fresh mapping. -/
def output (capture : L → Capture D F S Par I ε A) (slice : L → ByteArray)
    (binding : r.postBinding d = r.binding a)
    (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (native : L)
    (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (run : Runs (queue jobs) (capture native) (slice native))
    (info : (capture native).fields.info = none)
    (iplt : (capture native).fields.ifunc_sections = none)
    (interp : (capture native).fields.interp_phdr = none)
    (eh : (capture native).fields.eh_sec = none)
    (frames : r.frames native = plan.frames)
    (addresses : r.addresses native = plan.addresses)
    (buffer : r.buffer native = (do
      let z ← r.fresh native
      let i ← r.content native z
      let t ← r.tables native i
      r.headers native t))
    (capacity : Nat)
    (touches : List Nat)
    (covers : jobs.size ≤ capacity)
    (touch : ∀ i ∈ touches, i < capacity)
    (mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches)
    (bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.one.notes,jobs.four,jobs.five])
    (content : r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)))
    (tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
      r.tables native i = .ok (write i jobs.four))
    (headers : ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
      r.headers native t = .ok (write t jobs.five))
    (noId : r.emit native = r.buffer native)
    (identify : ∀ image, c.identify x image = some image)
    : Output r p a d := by
  obtain ⟨dyn,framesOff⟩ := direct jobs run info iplt interp eh
  refine ⟨binding,objects,plan,native,checked,assigned,jobs,dyn,framesOff,frames,addresses,
    buffer,capacity,touches,covers,touch,mapped,?_,content,tables,headers,noId,identify⟩
  rw [dyn,framesOff]
  simpa [DriverFreshZeros.Bounded] using bounded

#print axioms output
end LinkReference.Equivalence.DriverEmptyDynamic
