import DriverGatePairPilot
import DriverKeptGate

/-! Direct GNU WithoutGc. Compare the table's optional resolution with the
FnMut return before projecting away errors. The closure captures are selected
by settings, ordered objects, discarded and mid. The lookup at the reached
arguments and the native leaves remain contracts. -/
namespace LinkReference.Equivalence.DriverCommonGates
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native)
open DriverProductionRoot (between Front calls)
open DriverKeptGate (Carrier Site returned)
open DriverGatePair (Work leaves)

variable {ε A M R B : Type}

/-- resolve_finish and the successive mutations in resolution::run. -/
structure Steps (ε A : Type) where
  raw : Except ε A
  bounds : A → A
  provides : A → A
  install : A → A

def Steps.finish (s : Steps ε A) :=
  DriverFinishGate.closure s.raw s.bounds s.provides s.install

def Steps.job (s : Steps ε A) (k : Carrier A M R) (d : M) (a : A) :=
  k.pack (s.install (s.provides (s.bounds a))) d

def Steps.read (s : Steps ε A) (k : Carrier A M R) (d : M) (project : R → B) :=
  s.raw.toOption.map fun a => project (s.job k d a)

variable {T : Types} {G P D L O : Type}
  {r : Native T ε G P R D L} {j : Work (between T).types ε P R D O}
  {f : Front T} {t : Calls T} {g : G} {pop : P}
  {k : Carrier A M R} {slice : T.Dropped → M}

abbrev Plan (T : Types) (ε A : Type) :=
  T.Settings → List T.Object → T.Dropped → T.Winners → Steps ε A

/-- Leave undefined and all other table operations in place. -/
def table (t : Calls T) (plan : Plan T ε A) (k : Carrier A M R)
    (slice : T.Dropped → M) (project : R → T.Binding) : Calls T :=
  {t with bind := fun x us d w => (plan x us d w).read k (slice d) project}

variable {plan : Plan T ε A}
  {p : DriverProductionObserve.Prepared (calls f (table t plan k slice r.binding)) (r.settings g) (r.objects pop)}

def reached (p : DriverProductionObserve.Prepared (calls f (table t plan k slice r.binding))
    (r.settings g) (r.objects pop)) :=
  plan (r.settings g) (r.objects pop) p.dropped p.winners

/-- Keep the native bind site, including its marked alternative. The only
equation about finish is local to the actual discarded and mid. -/
theorem result (h : DriverFinishGate.Ready r (leaves r j) pop p)
    (site : Site k r pop slice (t.collects (r.settings g)))
    (capture : site.finish p.dropped =
      (plan (r.settings g) (r.objects pop) p.dropped (r.winners pop)).finish) :
    r.bind pop = (reached p).raw.map ((reached p).job k (slice p.dropped)) := by
  have off : t.collects (r.settings g) = false := p.off
  have arm := ((DriverProductionGuards.disabled_arm off site.edges site.tests
    (fun _ => false)).2.2.2 site.work site.ready).2
  rw [h.winners] at capture
  rw [site.bind,h.comdat]
  change returned k _ _ _ _ (site.finish p.dropped) _ = _
  rw [returned,arm,capture]
  unfold reached Steps.finish Steps.job
  cases (plan (r.settings g) (r.objects pop) p.dropped p.winners).raw <;> rfl

theorem binding (h : DriverFinishGate.Ready r (leaves r j) pop p)
    (site : Site k r pop slice (t.collects (r.settings g)))
    (capture : site.finish p.dropped =
      (plan (r.settings g) (r.objects pop) p.dropped (r.winners pop)).finish) :
    (table t plan k slice r.binding).bind (r.settings g) (r.objects pop)
      p.dropped p.winners = (r.bind pop).toOption.map r.binding := by
  rw [result h site capture]
  change (reached p).read k (slice p.dropped) r.binding = _
  unfold Steps.read
  cases (reached p).raw <;> rfl

#print axioms result
#print axioms binding
end LinkReference.Equivalence.DriverCommonGates
