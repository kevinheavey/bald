import DriverNoIdEmit

/-! The stripped ld.bfd pair. Recover the arguments of DriverNamedBytes.commit
from one execution. No second assignment, writer or image. -/
namespace LinkReference.Equivalence.DriverWriterFinal
open DriverNoIdEmit DriverProductionObserve DriverScopeJoin
open DriverProductionRoot (Front calls between)
open DriverFreshExits (argv)
open DriverFinishId.Production (pcFinish)
open LinkRoutes (Types Calls zeros write)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L α : Type}
  {r : Native T ε G P R D L} {u : Caller r} {front : Front T} {t : Calls T}
  {fs : CoreLink.Files} {options : T.Settings → LinkFinish.Options}
  {bytes : T.Settings → Nat → ByteArray} {a : R} {d : D}

local notation "driver" => calls front (tail t options bytes)
local notation "pipe" => driven (i := between T) driver

/-- DriverProductionOutcome.route with its extracted noId as whole.
The two installations agree even away from the selected settings. -/
theorem route_eq (whole : ByteArray → Option ByteArray) (shared : ∀ b, whole b = some b) :
    { driver with identify := fun s b =>
      if (options s).buildId.isNone then whole b else (driver).identify s b } = driver := by
  have same : (fun s b => if (options s).buildId.isNone then whole b
      else (driver).identify s b) = (driver).identify := by
    funext s b
    change (if (options s).buildId.isNone then whole b else _) =
      DriverIdentifyCall.call (((options s).buildId.map LinkFinish.BuildId.size).map (bytes s)) b
    cases h : (options s).buildId with
    | none => exact shared b
    | some v =>
      change DriverIdentifyCall.call (((options s).buildId.map LinkFinish.BuildId.size).map
        (bytes s)) b = _
      rw [h]
  exact congrArg (fun identify => { driver with identify }) same

variable (e : Execution u front (tail t options bytes) fs)

/-- Native facts up to headers, with the same layout at the build ID site.
In particular no noId or identify equation is a field. -/
structure Before (a : R) (d : D) (α : Type) where
  native : L
  site : Site r options (r.settings e.g) native α
  binding : r.postBinding d = r.binding a
  objects : r.postObjects d = r.objects e.pop
  plan : Layout driver (r.settings e.g) (r.postObjects d) (r.postBinding d)
      e.prep.classes ((driver).kept e.prep.dropped)
  checked : r.checked d = (r.layout d).bind r.emit
  assigned : r.layout d = .ok native
  jobs : Writers driver (r.settings e.g) (r.objects e.pop) (r.binding a)
      plan.frames plan.addresses
  staticImage : jobs.two = []
  noFrames : jobs.three = []
  frames : r.frames native = plan.frames
  addresses : r.addresses native = plan.addresses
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
  bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.two,jobs.three,jobs.one.notes,jobs.four,jobs.five]
  content : r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes))
  tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
      r.tables native i = .ok (write i jobs.four)
  headers : ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
      r.headers native t = .ok (write t jobs.five)

variable (pack : LinkFinish.Options → T.Settings) (project : ∀ f, options (pack f) = f)
  (cmd : front.command fs argv = some (pack pcFinish,paths))
  (bound : r.bind e.pop = .ok a) (ok : r.diagnose e.pop a = .ok d)
  (w : Before e a d α)

def assembled (project : ∀ f, options (pack f) = f)
    (cmd : front.command fs argv = some (pack pcFinish,paths))
    (bound : r.bind e.pop = .ok a) : Output r e.prep a d :=
  output e pack project cmd bound w.site w.binding w.objects w.plan w.checked w.assigned
    w.jobs w.staticImage w.noFrames w.frames w.addresses w.buffer w.capacity w.touches
    w.covers w.touch w.mapped w.bounded w.content w.tables w.headers

def selected (a : R) : DriverProductionRoot.Program T :=
  ⟨r.settings e.g,r.objects e.pop,r.binding a,t.kept e.prep.dropped⟩

local notation "x" => selected e a
local notation "loc" => (t.sections w.plan.frames,w.plan.addresses)

include project cmd bound ok in
theorem reached :
    Observed driver fs argv {r with run := u.run, expanded := u.expanded fs} e.pop ∧
    u.run fs argv = r.buffer w.native ∧
    r.buffer w.native = .ok w.jobs.image ∧
    LinkRoutes.Stage.link driver fs argv = (r.buffer w.native).toOption ∧
    (pipe).select fs argv = some x ∧
    (pipe).scan x = some w.plan.slots ∧
    (pipe).place x w.plan.slots = some loc ∧
    (options (x).settings).buildId = none ∧
    (∀ ds, (driver).dynamic (x).settings (x).files (x).binding (loc).1 (loc).2 = some ds →
      ds = []) ∧
    (pipe).write x w.plan.slots loc = (r.buffer w.native).toOption := by
  let o := assembled e pack w project cmd bound
  have obs := e.observed (by
    intro b hb y hy
    obtain rfl := Except.ok.inj (bound.symm.trans hb)
    obtain rfl := Except.ok.inj (ok.symm.trans hy)
    exact ⟨o⟩)
  have run := (returned e pack project cmd bound w.site ok w.checked w.assigned).1
  obtain ⟨native,stage⟩ := e.image bound ok o
  have buf : r.buffer w.native = .ok w.jobs.image := run.symm.trans native
  have link : LinkRoutes.Stage.link driver fs argv = (r.buffer w.native).toOption := by
    rw [buf]; exact stage
  have chosen : (pipe).select fs argv = some x := by
    change LinkRoutes.Stage.inputs _ _ _ = _
    rw [e.inputs,bound]; rfl
  have off := (DriverFinishId.Production.selected front (tail t options bytes)
    options pack project cmd chosen).2.1
  have round := w.plan.round (d := e.prep.dropped) (by rw [w.objects]; exact e.prep.comdat)
    (by rw [w.objects]; exact e.prep.classify)
  have last := w.plan.last (d := e.prep.dropped) (by rw [w.objects]; exact e.prep.comdat)
    (by rw [w.objects]; exact e.prep.classify)
  have prog : (⟨r.settings e.g,r.postObjects d,r.postBinding d,(driver).kept e.prep.dropped⟩ :
      DriverProductionRoot.Program T) = x := by
    unfold selected
    rw [w.objects,w.binding]
    rfl
  rw [prog] at round last
  obtain ⟨slots,frames,assigned⟩ := round
  have checked := e.gates.diagnose a bound
  rw [ok] at checked
  change (driver).undefined (x).settings (x).files (x).binding (x).live = some () at checked
  have scanned : (pipe).scan x = some w.plan.slots := by
    unfold driven
    dsimp only
    rw [checked,last]
    exact slots
  have placed : (pipe).place x w.plan.slots = some loc := by
    simp only [driven,LinkRoutes.Stage.arrange,LinkRoutes.Stage.assign,last,frames,assigned]
    rfl
  refine ⟨obs,run,buf,link,chosen,scanned,placed,off,fun _ h =>
    (Option.some.inj (h.symm.trans w.jobs.dynamic)).trans w.staticImage,?_⟩
  rw [← driven_link] at link
  unfold Pipeline.link at link
  rw [chosen] at link
  change ((pipe).scan x).bind _ = _ at link
  rw [scanned] at link
  change ((pipe).place x w.plan.slots).bind _ = _ at link
  rw [placed] at link
  change ((pipe).write x w.plan.slots loc).bind ((pipe).finish x loc) = _ at link
  rw [← link]
  cases (pipe).write x w.plan.slots loc with
  | none => rfl
  | some b => exact (o.identify b).symm

#print axioms route_eq
#print axioms reached
end LinkReference.Equivalence.DriverWriterFinal
