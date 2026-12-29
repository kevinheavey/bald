import DriverEmptyUnwindLayout

/-! Assemble the existing Output on the caller's table. Supply the
remaining writer equations independently. The bounds obligation omits
the unwind group, whose operations are derived below. -/
namespace LinkReference.Equivalence.DriverEmptyUnwind
open LinkRoutes DriverProductionObserve
open DriverProductionObserve.WriterShortcut

variable {T : Types} {ε G P R U L : Type} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {r : Sites T ε G P R U L} {p : Prepared c x us} {a : R} {d : U}
  {D F S Par I E A : Type} {m : Fields D F S}

def output
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (native : L) (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (staticImage : jobs.two = [])
    (site : FrameSite plan m) (empty : site.size = 0) (miss : site.referenced = some false)
    (info : m.info = none) (ifunc : m.ifunc_sections = none) (interp : m.interp_phdr = none)
    (serial : Bool) (callbacks : CallsAt Par I E A) (par : Par) (z : ByteArray)
    (observe : Block → Option Stores)
    (call : c.unwind x (r.postObjects d) (r.postBinding d) (c.sections plan.frames) plan.addresses =
      scheduled (execute m serial callbacks par z) observe)
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    (buffer : r.buffer native = (do
      let initial ← r.fresh native
      let i ← r.content native initial
      let t ← r.tables native i
      r.headers native t))
    (capacity : Nat) (touches : List Nat) (covers : jobs.size ≤ capacity)
    (touch : ∀ i ∈ touches, i < capacity)
    (mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches)
    (bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.two,jobs.one.notes,jobs.four,jobs.five])
    (content : r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)))
    (tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
      r.tables native i = .ok (write i jobs.four))
    (headers : ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
      r.headers native t = .ok (write t jobs.five))
    (noId : r.emit native = r.buffer native)
    (identify : ∀ image, c.identify x image = some image) : Output r p a d := by
  have none_ := (direct objects binding site empty miss info ifunc interp serial callbacks par z
    observe call jobs).1
  refine ⟨binding,objects,plan,native,checked,assigned,jobs,staticImage,none_,frames,addresses,
    buffer,capacity,touches,covers,touch,mapped,?_,content,tables,headers,noId,identify⟩
  intro w mem s hit
  rw [none_] at mem
  apply bounded w _ s hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  have ne : w ≠ [] := by intro eq; rw [eq] at hit; cases hit
  simp only [ne,false_or] at mem
  exact mem

#print axioms output
end LinkReference.Equivalence.DriverEmptyUnwind
