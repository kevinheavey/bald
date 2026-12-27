import DriverFreshZeros
import DriverProductionObserveResolve
import DriverProductionObserveLayout
import DriverProductionObserveWrite

/-! Local return equations at the boundaries of the single-worker GNU path.

The caller supplies its own procedures and return values. There is no
interpreter here for the Rust entry point. In particular an error from
resolve_finish or diagnose_live_undefined propagates with its original
payload. The records below say which local results a translation must
expose. They do not follow from the MIR word check alone. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule

/-- G is the expanded batch, P the prepared population, R the native
resolution, D the post-diagnostic state and L the writer's layout.
These types may retain more than the table projections. In particular
R and D need not coincide. -/
structure Sites (T : Types) (ε G P R D L : Type) where
  run : T.Files → T.Args → Except ε ByteArray
  expand : T.Files → T.Args → Except ε G
  expanded : G → Except ε ByteArray
  load : G → Except ε P
  finish : P → Except ε ByteArray
  bind : P → Except ε R
  binding : R → T.Binding
  bound : P → R → Except ε ByteArray
  diagnose : P → R → Except ε D
  checked : D → Except ε ByteArray
  layout : D → Except ε L
  emit : L → Except ε ByteArray
  buffer : L → Except ε ByteArray
  fresh : L → Except ε ByteArray
  content : L → ByteArray → Except ε ByteArray
  tables : L → ByteArray → Except ε ByteArray
  headers : L → ByteArray → Except ε ByteArray
  frames : L → T.Shape
  addresses : L → T.Addresses
  settings : G → T.Settings
  objects : P → List T.Object
  globals : P → Except ε T.Shards
  comdat : P → Except ε T.Dropped
  winners : P → T.Winners
  classify : P → Except ε T.Classes
  kept : R → Nat → Nat → Bool
  postBinding : D → T.Binding
  postObjects : D → List T.Object

variable {T : Types} {ε G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {fs : T.Files} {args : T.Args}
  {r : Sites T ε G P R D L} {pop : P}

/-- The two caller reductions before finish, for the observed expanded
batch only. load includes materialization, all status checks and origin
updates. No assertion about the result of finish. -/
structure Entry (r : Sites T ε G P R D L) (fs : T.Files) (args : T.Args)
    (group : G) (pop : P) : Prop where
  run : r.run fs args = (r.expand fs args).bind r.expanded
  opened : r.expand fs args = .ok group
  expanded : r.expanded group = (r.load group).bind r.finish
  loaded : r.load group = .ok pop

theorem Entry.result {g} (e : Entry r fs args g pop) :
    r.run fs args = r.finish pop := by
  rw [e.run,e.opened]
  change r.expanded g = _
  rw [e.expanded,e.loaded]; rfl

/-- Local obligations at the two error exits. The second pair is
requested only after the first returned a resolution. -/
structure Gates (r : Sites T ε G P R D L) (pop : P) (p : Prepared c x us) : Prop where
  globals : r.globals pop = .ok p.shards
  comdat : r.comdat pop = .ok p.dropped
  winners : r.winners pop = p.winners
  classify : r.classify pop = .ok p.classes
  kept : ∀ a, r.bind pop = .ok a → r.kept a = c.kept p.dropped
  finish : r.finish pop = (r.bind pop).bind (r.bound pop)
  bind : c.bind x us p.dropped p.winners = (r.bind pop).toOption.map r.binding
  bound : ∀ a, r.bind pop = .ok a →
    r.bound pop a = (r.diagnose pop a).bind r.checked
  diagnose : ∀ a, r.bind pop = .ok a →
    c.undefined x us (r.binding a) (c.kept p.dropped) =
      (r.diagnose pop a).toOption.map (fun _ => ())

/-- Only the actually checked continuation owes a layout and an image.
The layout equations use the binding before diagnosis. Supplying them
requires preservation of the fields consumed downstream, even when
the native D contains mutations. The buffer is observed before the
no-build-ID return. The two empty jobs correspond to the synthetic
dynamic and unwind events of the static shortcut. -/
structure Output (r : Sites T ε G P R D L) (p : Prepared c x us) (a : R) (d : D) where
  binding : r.postBinding d = r.binding a
  objects : r.postObjects d = us
  plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped)
  native : L
  checked : r.checked d = (r.layout d).bind r.emit
  assigned : r.layout d = .ok native
  jobs : Writers c x us (r.binding a) plan.frames plan.addresses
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
  noId : r.emit native = r.buffer native
  identify : ∀ image, c.identify x image = some image

variable {p : Prepared c x us} {a : R} {d : D}

theorem Output.fresh (o : Output r p a d) : r.fresh o.native = .ok (zeros o.jobs.size) := by
  have ok := o.mapped.trans (DriverFreshZeros.mapped_eq o.covers o.touch)
  cases h : r.fresh o.native <;> rw [h] at ok
  · cases ok
  · cases Option.some.inj ok; rfl

theorem Output.result (o : Output r p a d) : r.checked d = .ok o.jobs.image := by
  rw [o.checked,o.assigned]
  change r.emit o.native = _
  have tables := o.tables _ o.content
  have headers := o.headers _ _ o.content tables
  rw [o.noId,o.buffer,o.fresh]
  have ok {α β : Type} (v : α) (f : α → Except ε β) : (Except.ok v >>= f) = f v := rfl
  simp only [ok,o.content,tables,headers,
    Writers.image,o.staticImage,o.noFrames]
  rfl

theorem Output.execute (o : Output r p a d) {s : State T} {xs : T.Inputs}
    (cmd : s.command = some (x,xs)) (objs : s.objects = some us)
    (bound : s.binding = some (r.binding a)) (cls : s.classes = some p.classes)
    (live : s.live = some (c.kept p.dropped)) (hint : s.hints = c.first) :
    ∃ t, Does c serial fs args s (layoutTrace ++ writeTrace true) t ∧
      t.out = some o.jobs.image := by
  have laid := o.plan.does (mix := serial) (fs := fs) (args := args) cmd
    (objs.trans (congrArg some o.objects.symm)) (bound.trans (congrArg some o.binding.symm)) cls live hint
  suffices ∀ u, Does c serial fs args s layoutTrace u →
      u.command = some (x,xs) → u.objects = some us → u.binding = some (r.binding a) →
      u.frames = some o.plan.frames → u.addresses = some o.plan.addresses →
      u.settled = some () → ∃ t, Does c serial fs args s (layoutTrace ++ writeTrace true) t ∧
        t.out = some o.jobs.image from this _ laid cmd objs bound rfl rfl rfl
  intro u run hc hu hb hf ha hs
  obtain ⟨t,steps,out⟩ := o.jobs.does (mix := serial) (fs := fs) (args := args)
    hc hu hb hf ha hs (out := o.jobs.image) (by rw [serial,o.jobs.serial,o.identify])
  exact ⟨t,append run steps,out⟩

#print axioms Entry.result
#print axioms Output.fresh
#print axioms Output.result
#print axioms Output.execute
end LinkReference.Equivalence.DriverProductionObserve
