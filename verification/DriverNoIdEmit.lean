import DriverFinishIdProduction
import DriverScopeJoinWriter

/-! The in-memory return at bald-output's write_build_id call. The native
obligations here are the origin of the layout request and the local call
equation, including propagation of buffer errors. Neither follows from
Sites alone. No observation of publication or of the steps inside buffer. -/
namespace LinkReference.Equivalence.DriverNoIdEmit
open DriverFinishId DriverFinishId.Production DriverNoBuildId DriverIdentifyCall
open DriverProductionRoot (Front calls between)
open DriverProductionObserve (Native Output paths Layout Writers)
open DriverScopeJoin (Execution Caller)
open DriverFreshExits (argv)
open LinkRoutes (Types Calls zeros write)

variable {ε G P R D L α : Type}

/-- Keep the arguments of record_written visible before projecting the
image. The whole arm only lends a shared slice. Leave all descriptor
handling (including hashes and failures) to the native continuation. -/
def finishBuffer (info : Option Fixed) (digest : Option (ByteArray → α))
    (descriptor : Nat → ByteArray → ByteArray → Except ε (ByteArray × Option (UInt64 × α)))
    (buffer : Except ε ByteArray) : Except ε (ByteArray × Option (UInt64 × α)) := do
  let b ← buffer
  match decision digest info b with
  | .whole recorded => return (b,recorded)
  | .descriptor pos bytes => descriptor pos bytes b

theorem missing (digest : Option (ByteArray → α)) (descriptor)
    (buffer : Except ε ByteArray) :
    finishBuffer none digest descriptor buffer =
      buffer.map (fun b => (b,digest.map fun hash => (b.size.toUInt64,hash b))) ∧
    (finishBuffer none digest descriptor buffer).map Prod.fst = buffer := by
  cases buffer <;> exact ⟨rfl,rfl⟩

variable {T : Types}

/-- Install the same Calls.identify as DriverFinishId.Production.returned
before attaching the eager front. Keep the remaining tail unchanged. -/
def tail (t : Calls T) (options : T.Settings → LinkFinish.Options)
    (bytes : T.Settings → Nat → ByteArray) : Calls T :=
  { t with identify := fun s => call (DriverNoIdAtFinish.payload (widths options) bytes s) }

variable {r : Native T ε G P R D L} {u : Caller r} {front : Front T} {t : Calls T}
  {fs : CoreLink.Files} {options : T.Settings → LinkFinish.Options}
  {bytes : T.Settings → Nat → ByteArray} {a : R} {d : D} {native : L}

local notation "driver" => calls front (tail t options bytes)

/-- Evidence at the assigned layout only. The layout filter and note
constructor can be arbitrary. A stale request from a different command
cannot be justified by the buffer being readable or the bytes matching. -/
structure Site (r : Native T ε G P R D L) (options : T.Settings → LinkFinish.Options)
    (s : T.Settings) (native : L) (α : Type) where
  table : Option SystemLink.Scripted.Table
  place : Nat → Fixed
  info : Option Fixed
  origin : info = metadata (widths options s) table place
  digest : Option (ByteArray → α)
  descriptor : Nat → ByteArray → ByteArray → Except ε (ByteArray × Option (UInt64 × α))
  emit : r.emit native =
    (finishBuffer info digest descriptor (r.buffer native)).map Prod.fst

/-- Layout and writer inputs independent of the command. No finished
bytes or success flag are part of this projection. -/
structure Inputs (ε α : Type) where
  table : Option SystemLink.Scripted.Table
  place : Nat → Fixed
  digest : Option (ByteArray → α)
  descriptor : Nat → ByteArray → ByteArray → Except ε (ByteArray × Option (UInt64 × α))

/-- Optional length from layout-bin before the script filter. Some 0 is live. -/
structure Capture (ε α : Type) extends Inputs ε α where
  width : Option Nat

def Capture.info (c : Capture ε α) : Option Fixed :=
  if discarded c.table then none else c.width.map c.place

/-- Supply only the emit field. In particular checked, layout and buffer
stay on the original table. Their caller equations still need proof. -/
def projectEmit (r : Native T ε G P R D L) (read : L → Capture ε α) :
    Native T ε G P R D L :=
  { r with emit := fun l =>
      let c := read l
      (finishBuffer c.info c.digest c.descriptor (r.buffer l)).map Prod.fst }

/-- The projected implementation discharges both site equations from
one input agreement at the reached native layout. -/
def captured (r : Native T ε G P R D L) (read : L → Capture ε α)
    (options : T.Settings → LinkFinish.Options) (s : T.Settings) (native : L)
    (same : (read native).width = (options s).buildId.map LinkFinish.BuildId.size) :
    Site (projectEmit r read) options s native α := by
  let c := read native
  refine ⟨c.table,c.place,c.info,?_,c.digest,c.descriptor,rfl⟩
  change c.width = _ at same
  unfold Capture.info metadata widths
  dsimp only
  rw [← same]
  cases c.width <;> cases discarded c.table <;> rfl

variable (e : Execution u front (tail t options bytes) fs)
  (pack : LinkFinish.Options → T.Settings) (project : ∀ f, options (pack f) = f)
  (cmd : front.command fs argv = some (pack pcFinish,paths))
  (bound : r.bind e.pop = .ok a)
  (site : Site r options (r.settings e.g) native α)

include project cmd bound in
theorem fields :
    site.info = none ∧ r.emit native = r.buffer native ∧
    ∀ image, (driver).identify (r.settings e.g) image = some image := by
  let x : DriverProductionRoot.Program T :=
    ⟨r.settings e.g,r.objects e.pop,r.binding a,t.kept e.prep.dropped⟩
  have chosen : (driven (i := between T) driver).select fs argv = some x := by
    change LinkRoutes.Stage.inputs _ _ _ = _
    rw [e.inputs,bound]
    rfl
  have off : (options (r.settings e.g)).buildId = none :=
    (DriverFinishId.Production.selected front (tail t options bytes) options pack project
      (fs := fs) (x := x) cmd chosen).2.1
  have absent : site.info = none := by
    rw [site.origin]
    apply (DriverNoIdAtFinish.absent _ _ _).2
    left
    change (options (r.settings e.g)).buildId.map LinkFinish.BuildId.size = none
    rw [off]
    rfl
  refine ⟨absent,?_,?_⟩
  · rw [site.emit,absent]
    exact (missing _ _ _).2
  · intro image
    change call (((options (r.settings e.g)).buildId.map LinkFinish.BuildId.size).map
      (bytes (r.settings e.g))) image = _
    rw [off]
    rfl

include project cmd bound site in
/-- Follow the very same native call through diagnosis and layout, even
when buffer returns an error. No writer success or image premise. -/
theorem returned (ok : r.diagnose e.pop a = .ok d)
    (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native) :
    u.run fs argv = r.buffer native ∧
    ∀ b, r.buffer native = .ok b →
      finishBuffer site.info site.digest site.descriptor (r.buffer native) =
        .ok (b,site.digest.map fun hash => (b.size.toUInt64,hash b)) ∧
      (driver).identify (r.settings e.g) b = some b := by
  obtain ⟨absent,noId,identify⟩ := fields e pack project cmd bound site
  constructor
  · rw [e.run,bound]
    change (r.diagnose e.pop a).bind r.checked = _
    rw [ok]
    change r.checked d = _
    rw [checked,assigned]
    exact noId
  · intro b h
    rw [absent,h]
    exact ⟨rfl,identify b⟩

/-- A layout retaining the caller settings can supply the width directly.
Use that projection on every layout, including ones with live requests.
The local checked equation still concerns the original post-diagnostic
state and the original buffer. No emit, request or identify law is needed. -/
def fromLayout {σ : Type} (settings : L → σ) (options : σ → LinkFinish.Options)
    (read : L → Inputs ε α) (l : L) : Capture ε α :=
  ⟨read l,(options (settings l)).buildId.map LinkFinish.BuildId.size⟩

include project cmd in
theorem projectedReturn (settings : L → T.Settings) (read : L → Inputs ε α)
    {caller : Caller (projectEmit r (fromLayout settings options read))}
    (run : Execution caller front (tail t options bytes) fs)
    (bind : r.bind run.pop = .ok a) (ok : r.diagnose run.pop a = .ok d)
    (checked : r.checked d = (r.layout d).bind (projectEmit r (fromLayout settings options read)).emit)
    (assigned : r.layout d = .ok native) (kept : settings native = r.settings run.g) :
    caller.run fs argv = r.buffer native ∧
    (projectEmit r (fromLayout settings options read)).emit native = r.buffer native ∧
    ∀ image, (driver).identify (r.settings run.g) image = some image := by
  have same : (fromLayout settings options read native).width =
      (options (r.settings run.g)).buildId.map LinkFinish.BuildId.size := by
    rw [← kept]
    rfl
  let observed := captured r (fromLayout settings options read) options (r.settings run.g) native same
  exact ⟨(returned run pack project cmd bind observed ok checked assigned).1,
    (fields run pack project cmd bind observed).2⟩

/-- Assemble the Output consumed by Execution.image. Its native layout
is exactly the one used for both the buffer and the metadata observation.
The supplied writer obligations stop at headers. -/
def output (project : ∀ f, options (pack f) = f)
    (cmd : front.command fs argv = some (pack pcFinish,paths))
    (bound : r.bind e.pop = .ok a)
    (site : Site r options (r.settings e.g) native α)
    (binding : r.postBinding d = r.binding a)
    (objects : r.postObjects d = r.objects e.pop)
    (plan : Layout driver (r.settings e.g) (r.postObjects d) (r.postBinding d)
      e.prep.classes ((driver).kept e.prep.dropped))
    (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (jobs : Writers driver (r.settings e.g) (r.objects e.pop) (r.binding a)
      plan.frames plan.addresses)
    (staticImage : jobs.two = []) (noFrames : jobs.three = [])
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    (buffer : r.buffer native = (do
      let z ← r.fresh native
      let i ← r.content native z
      let t ← r.tables native i
      r.headers native t))
    (capacity : Nat) (touches : List Nat) (covers : jobs.size ≤ capacity)
    (touch : ∀ i ∈ touches, i < capacity)
    (mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches)
    (bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.two,jobs.three,jobs.one.notes,jobs.four,jobs.five])
    (content : r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)))
    (tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
      r.tables native i = .ok (write i jobs.four))
    (headers : ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
      r.headers native t = .ok (write t jobs.five)) : Output r e.prep a d :=
  let facts := fields e pack project cmd bound site
  ⟨binding,objects,plan,native,checked,assigned,jobs,staticImage,noFrames,frames,addresses,
    buffer,capacity,touches,covers,touch,mapped,bounded,content,tables,headers,facts.2.1,facts.2.2⟩

#print axioms projectedReturn
#print axioms captured
#print axioms output
#print axioms missing
#print axioms fields
#print axioms returned
end LinkReference.Equivalence.DriverNoIdEmit
