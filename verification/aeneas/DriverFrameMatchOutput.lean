import DriverFrameMatchRoute
import DriverEmptyDynamicOutput

/-! Construct the success record consumed by DriverScopeJoin with the
capture at precisely the returned layout. The independent schedule proof
in DriverEmptyDynamic supplies both empty jobs. -/
namespace LinkReference.Equivalence.DriverFrameMatch
open LinkRoutes DriverProductionObserve DriverEmptyDynamic
open DriverEmptyUnwind (FrameSite Ids)
open DriverFrameStorage DriverFrameRoute SystemLink DriverGnuDomain

variable {T : Types} {ε G P R U L D F S Par I A B E V : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R U L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : U}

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
    {disk args selection} {initial rows : Table} {ops : List (Index × Edit)}
    (ask : AsksSystemFor inv disk args selection)
    (files : ∀ file ∈ selection.link.source.files,
      Direct disk file.path ∧ disk.read file.path = some file.bytes)
    (made : Produced selection.link.source initial)
    (edited : ops.foldlM edit initial = some rows)
    (site : FrameSite plan (capture native).fields)
    (js : List Index) (slow : Unit → Option Bool)
    (scan : site.referenced = referenced rows js slow)
    (data : E) (finish : Ids S → Option B) (assign : B → Ids S → Option V)
    (h : Bridge r d site (plain data finish assign))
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
  obtain ⟨same,off⟩ := ordinary ask files made edited js slow scan h assigned rfl
    (plain_base data finish assign)
  exact DriverEmptyDynamic.output capture slice binding objects plan native checked assigned
    jobs run info iplt interp off same addresses buffer capacity touches covers touch mapped
    bounded content tables headers noId identify

#print axioms output
end LinkReference.Equivalence.DriverFrameMatch
