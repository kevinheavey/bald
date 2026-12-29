import DriverEmptyDynamicInstall
import DriverEmptyDynamicOutput
import DriverEmptyUnwindOutput

/-! One write_sections capture on the layout returned after diagnosis.
The caller still owes frame preparation and assignment correspondence,
the three dynamic guards, and the dispatch accounting for its actual
linearization. No second unwind log or hypothetical callback is needed. -/
namespace LinkReference.Equivalence.DriverStaticSchedule
open LinkRoutes DriverProductionObserve DriverProductionObserve.WriterShortcut
open DriverEmptyDynamic DriverAppliedJobs DriverJobJoin

variable {T : Types} {ε G P R U L D F S Par I A : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R U L}
  {p : Prepared c x us} {a : R} {d : U}
  {capture : L → Capture D F S Par I ε A}

/-- Keep the worker choices, barrier events and returned bytes together.
The ticket budget depends on the actual branch, including on join paths.
No condition on the potential costs of omitted callbacks. -/
structure Schedule (ws : List Stores) (v : Capture D F S Par I ε A) (z : ByteArray) where
  ticks : List (Option Nat)
  events : List Event
  result : ByteArray
  budget : ∃ arms n, scheduled v z = some arms ∧
    (ticks.filterMap id).Perm (tickets n arms)
  completed : applyJobs ws z ticks = some (events,result)

theorem Schedule.runs {ws : List Stores} {v : Capture D F S Par I ε A} {z : ByteArray}
    (s : Schedule ws v z) : Runs ws v z := by
  obtain ⟨arms,n,ran,perm⟩ := s.budget
  exact ⟨arms,n,s.ticks,s.events,s.result,ran,perm,s.completed⟩

/-- Recover the unwind call equation on the very same dispatch used for
ticket accounting. Even a missing observation at every cut suffices on
this path. Nothing here relies on successful content or separate stores. -/
theorem Schedule.direct {post : List T.Object} {binding b : T.Binding}
    {k : T.Classes} {live : Nat → Nat → Bool}
    {plan : Layout c x post binding k live}
    {v : Capture D F S Par I ε A} {z : ByteArray}
    (w : Writers c x us b plan.frames plan.addresses)
    (s : Schedule (queue w) v z)
    (objects : post = us) (same : binding = b)
    (site : DriverEmptyUnwind.FrameSite plan v.fields)
    (empty : site.size = 0) (miss : site.referenced = some false)
    (info : v.fields.info = none) (iplt : v.fields.ifunc_sections = none)
    (interp : v.fields.interp_phdr = none) :
    w.two = [] ∧ w.three = [] ∧
    DriverEmptyUnwind.Issued (v.run z) s.events ∧
    ∀ observe, c.unwind x post binding (c.sections plan.frames) plan.addresses =
      DriverEmptyUnwind.scheduled (v.run z) observe := by
  subst post binding
  have guard := site.guard empty miss
  obtain ⟨dyn,eh⟩ := DriverEmptyDynamic.direct w s.runs info iplt interp guard
  have call (observe : Block → Option Stores) :
      c.unwind x us b (c.sections plan.frames) plan.addresses =
        DriverEmptyUnwind.scheduled (v.run z) observe := by
    rw [w.unwind,eh,Capture.run,write_sections _ _ _ _ _ info iplt interp guard]
    rfl
  exact ⟨dyn,eh,DriverEmptyUnwind.issuedOfSchedule w (barrier s.completed).1
    (call fun _ => none),call⟩

#print axioms Schedule.direct

section Located
variable {locate : Locate T D F S Par I ε A} {b : T.Binding} {f : T.Shape}
  {addr : T.Addresses} {v : Capture D F S Par I ε A}

/-- On the merged dispatch adapter a single lookup discharges the budget
for *any* completed run. Keep its original ticks, events and bytes. -/
def Schedule.located (w : Writers (install c locate) x us b f addr)
    (found : locate x us b (c.sections f) addr = some (v,zeros w.size))
    {ts es out} (ok : applyJobs (queue w) (zeros w.size) ts = some (es,out)) :
    Schedule (queue w) v (zeros w.size) :=
  ⟨ts,es,out,conforms w found ok,ok⟩

/-- Construct the jobs for that adapter without even requesting successful
synthetic returns. Lookup uses the original binding and objects. Frame
preparation uses the post-diagnosis state of this same assigned layout. -/
def writers {k : T.Classes} {live : Nat → Nat → Bool}
    (plan : Layout (install c locate) x (r.postObjects d) (r.postBinding d) k live)
    (native : L) (assigned : r.layout d = .ok native)
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    {size : Nat} {one : Content} {four five : Stores}
    (found : locate x us (r.binding a) (c.sections (r.frames native)) (r.addresses native) =
      (r.layout d).toOption.map fun l => (capture l,zeros size))
    (frame : DriverEmptyUnwind.FrameSite plan (capture native).fields)
    (empty : frame.size = 0) (miss : frame.referenced = some false)
    (info : (capture native).fields.info = none)
    (iplt : (capture native).fields.ifunc_sections = none)
    (interp : (capture native).fields.interp_phdr = none)
    (extent : c.extent x (r.postObjects d) (r.postBinding d) (c.sections plan.frames)
      plan.addresses = some size)
    (contents : c.contents x (r.postObjects d) (r.postBinding d) (c.sections plan.frames)
      plan.addresses = some one)
    (tables : c.tables x (r.postObjects d) (r.postBinding d) (c.sections plan.frames)
      plan.addresses = some four)
    (headers : c.headers x (r.postObjects d) (r.postBinding d) (c.sections plan.frames)
      plan.addresses = some five) :
    { w : Writers (install c locate) x us (r.binding a) plan.frames plan.addresses //
      locate x us (r.binding a) (c.sections plan.frames) plan.addresses =
        some (capture native,zeros w.size) } := by
  rw [assigned,frames,addresses] at found
  change _ = some (capture native,zeros size) at found
  have same (op : List T.Object → T.Binding → Prop)
      (h : op (r.postObjects d) (r.postBinding d)) : op us (r.binding a) := by
    rwa [objects,binding] at h
  have branch := eligibility (capture native) (zeros size) info iplt interp
  rw [frame.guard empty miss] at branch
  refine ⟨⟨size,one,[],[],four,five,?_,?_,?_,?_,?_,?_⟩,found⟩
  · exact same (fun os b => c.extent x os b _ _ = some size) extent
  · exact same (fun os b => c.contents x os b _ _ = some one) contents
  · simp [install,found,branch]
  · simp [install,found,branch]
  · exact same (fun os b => c.tables x os b _ _ = some four) tables
  · exact same (fun os b => c.headers x os b _ _ = some five) headers

#print axioms writers
#print axioms Schedule.located
end Located

/-- On a cut or a failed content call this projection cannot yield
successful bytes. Keep the content error even after a partial write. -/
def contentResult (v : Capture D F S Par I ε A) (z : ByteArray) :
    Option (Except ε ByteArray) := do
  let (_, .returned ((status,_),bytes)) ← v.run z | none
  return status.map fun _ => bytes

/-- All native observations are indexed by the caller's existing Sites.
The prefix exposed to the workers is the same one used by content_side.
The buffer, table and header contracts are still required. -/
structure Evidence (r : Sites T ε G P R U L) (p : Prepared c x us) (a : R) (d : U)
    (capture : L → Capture D F S Par I ε A) where
  binding : r.postBinding d = r.binding a
  objects : r.postObjects d = us
  plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped)
  native : L
  checked : r.checked d = (r.layout d).bind r.emit
  assigned : r.layout d = .ok native
  frames : r.frames native = plan.frames
  addresses : r.addresses native = plan.addresses
  jobs : Writers c x us (r.binding a) plan.frames plan.addresses
  frame : DriverEmptyUnwind.FrameSite plan (capture native).fields
  empty : frame.size = 0
  miss : frame.referenced = some false
  info : (capture native).fields.info = none
  iplt : (capture native).fields.ifunc_sections = none
  interp : (capture native).fields.interp_phdr = none
  buffer : r.buffer native = (do
    let z ← r.fresh native
    let i ← r.content native z
    let t ← r.tables native i
    r.headers native t)
  capacity : Nat
  touches : List Nat
  covers : jobs.size ≤ capacity
  touch : ∀ i ∈ touches, i < capacity
  mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches
  schedule : Schedule (queue jobs) (capture native) (zeros jobs.size)
  bounded : DriverFreshZeros.Bounded jobs.size
    [jobs.one.inputs,jobs.one.notes,jobs.four,jobs.five]
  project : contentResult (capture native) (zeros jobs.size) =
    some (r.content native (zeros jobs.size))
  callback : (capture native).calls.content_side (capture native).par
    ((capture native).calls.new (zeros jobs.size)) =
      (.ok (),write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes))
  tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
    r.tables native i = .ok (write i jobs.four)
  headers : ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
    r.headers native t = .ok (write t jobs.five)
  noId : r.emit native = r.buffer native
  identify : ∀ image, c.identify x image = some image

namespace Evidence
variable (e : Evidence r p a d capture)

def output (e : Evidence r p a d capture) : Output r p a d := by
  have guard := e.frame.guard e.empty e.miss
  refine DriverEmptyDynamic.output capture (fun _ => zeros e.jobs.size)
    e.binding e.objects e.plan e.native e.checked e.assigned e.jobs e.schedule.runs
    e.info e.iplt e.interp guard e.frames e.addresses e.buffer e.capacity e.touches
    e.covers e.touch e.mapped e.bounded ?_ e.tables e.headers e.noId e.identify
  apply Option.some.inj
  rw [← e.project,contentResult,Capture.run,
    write_sections _ _ _ _ _ e.info e.iplt e.interp guard,e.callback]
  rfl

/-- Supply the unwind constructor's dynamic job, call and extra bound
from the same run. No observer is consulted on the shortcut. -/
def unwindOutput (e : Evidence r p a d capture) (observe : Block → Option Stores) :
    Output r p a d := by
  have facts := e.schedule.direct e.jobs e.objects e.binding e.frame e.empty e.miss
    e.info e.iplt e.interp
  refine DriverEmptyUnwind.output e.binding e.objects e.plan e.native e.checked e.assigned
    e.jobs facts.1 e.frame e.empty e.miss e.info e.iplt e.interp (capture e.native).serial
    (capture e.native).calls (capture e.native).par (zeros e.jobs.size) observe
    (facts.2.2.2 observe) e.frames e.addresses e.buffer e.capacity e.touches e.covers
    e.touch e.mapped ?_ e.output.content e.tables e.headers e.noId e.identify
  rw [facts.1]
  simpa [DriverFreshZeros.Bounded] using e.bounded

/-- The two constructions agree on the entire dependent record, including
the native layout and jobs, before comparing any output bytes. -/
theorem agreement (observe : Block → Option Stores) : e.output = e.unwindOutput observe := rfl

/-- Both workers retire exactly once in this log. Even a store that
restores the previous byte would change the corresponding history. -/
theorem retirements :
    history 1 e.schedule.events = [none] ∧ history 2 e.schedule.events = [none] := by
  obtain ⟨dyn,eh,_⟩ := e.schedule.direct e.jobs e.objects e.binding e.frame e.empty e.miss
    e.info e.iplt e.interp
  rw [returns e.schedule.completed (i := 1) (w := e.jobs.two) rfl,
    returns e.schedule.completed (i := 2) (w := e.jobs.three) rfl,dyn,eh]
  exact ⟨rfl,rfl⟩

theorem result (apart : Apart (queue e.jobs)) : e.schedule.result = e.jobs.image := by
  obtain ⟨joined,bytes,_⟩ := barrier e.schedule.completed
  rw [bytes,final_file joined _ apart]
  rfl

end Evidence

#print axioms Evidence.output
#print axioms Evidence.agreement
#print axioms Evidence.retirements
#print axioms Evidence.result
end LinkReference.Equivalence.DriverStaticSchedule
