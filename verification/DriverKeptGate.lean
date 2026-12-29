import DriverComdatPrepSites
import DriverProductionGuardsCalls

/-! The no-GC return of bald-elf-finish-resolution::resolution::run.
The binder can use a different symbol_discarded and can fail. The
diagnostic borrows discarded itself, which only marking could change.
Keep the slice and vector types abstract here for standalone verification. -/
namespace LinkReference.Equivalence.DriverKeptGate
open LinkRoutes DriverProductionObserve DriverProductionGuards

variable {M V A R ε : Type}

/-- Slice.val and Vec.val in DriverSuccessGatesMasks. -/
structure View (M V : Type) where
  rows : M → List (Option V)
  bits : V → List Bool

variable (v : View M V)

def masks (d : M) := (v.rows d).map (Option.map v.bits)

/-- The two lookups of DriverSuccessGates.dropped, before flattening
the vectors for DriverComdatPrep. -/
def discarded (d : M) (f s : Nat) : Bool :=
  match (v.rows d)[f]? with
  | some (some bits) => (v.bits bits).getD s false
  | _ => false

theorem lookup (d : M) :
    (fun f s => !(discarded v d f s)) = DriverComdatPrep.kept (masks v d) := by
  funext f s
  simp only [DriverComdatPrep.kept,masks,List.getElem?_map,discarded]
  cases (v.rows d)[f]? with
  | none => rfl
  | some row => cases row <;> rfl

/-- Register projection only. A is the successful resolution, R the
payload passed to diagnosis. No constraint on any resolution fields. -/
structure Carrier (A M R : Type) where
  pack : A → M → R
  read : R → M
  recover : ∀ a d, read (pack a d) = d

variable (k : Carrier A M R)

/-- Project the match on ResolveArm after the join. A failed finish
propagates before a diagnostic payload can be constructed. -/
def returned (gc : Bool) (work : Option Unit) (tests : Tests)
    (d : M) (finish : Except ε A) (marked : Except ε R) : Except ε R :=
  match arm gc work tests with
  | .off => finish.map fun a => k.pack a d
  | _ => marked

theorem preserved {gc : Bool} {work : Option Unit} (tests : Tests)
    (off : gc = false) (edges : Unit → Option Unit)
    (ready : prepass gc edges = some work)
    {d : M} {finish : Except ε A} {marked : Except ε R} {a : R}
    (ok : returned k gc work tests d finish marked = .ok a) :
    ∃ z, finish = .ok z ∧ a = k.pack z d ∧ k.read a = d := by
  have route := ((disabled_arm off edges tests (fun _ => false)).2.2.2 work ready).2
  rw [returned,route] at ok
  cases finish with
  | error => cases ok
  | ok z =>
    cases Except.ok.inj ok
    exact ⟨z,rfl,rfl,k.recover z d⟩

variable {T : Types} {G P D L : Type} (r : Sites T ε G P R D L)

/-- Preserve every other site, including the original bind. -/
def observe : Sites T ε G P R D L :=
  {r with kept := fun a f s => !(discarded v (k.read a) f s)}

variable {v k r} {c : Calls T} {x : T.Settings} {us : List T.Object} {pop : P}

/-- The bind site reads the COMDAT return of this population. The
continuations can depend arbitrarily on it. The prepass is projected
to a unit payload because only its discriminant is used here. -/
structure Site (k : Carrier A M R) (r : Sites T ε G P R D L) (pop : P)
    (slice : T.Dropped → M) (gc : Bool) where
  work : Option Unit
  edges : Unit → Option Unit
  tests : Tests
  finish : T.Dropped → Except ε A
  marked : T.Dropped → Except ε R
  ready : prepass gc edges = some work
  bind : r.bind pop = (r.comdat pop).bind fun d =>
    returned k gc work tests (slice d) (finish d) (marked d)

/-- Preserve the actual slice, including its length and absent rows.
Pointwise agreement alone would allow trimming trailing absent rows. -/
theorem payload (p : Prepared c x us) {slice : T.Dropped → M}
    (site : Site k r pop slice (c.collects x))
    (comdat : r.comdat pop = .ok p.dropped) (a : R) (ok : r.bind pop = .ok a) :
    k.read a = slice p.dropped := by
  rw [site.bind,comdat] at ok
  change returned k _ _ _ (slice p.dropped) (site.finish p.dropped)
    (site.marked p.dropped) = .ok a at ok
  obtain ⟨_,_,_,same⟩ := preserved k site.tests p.off site.edges site.ready ok
  exact same

/-- Exact Gates.kept field for any successful binding. Only the row
representation at this particular drop result needs to agree. -/
theorem kept (p : Prepared c x us) {slice : T.Dropped → M}
    (site : Site k r pop slice (c.collects x))
    (comdat : r.comdat pop = .ok p.dropped)
    (rows : T.Dropped → List DriverComdatPrep.Mask)
    (copy : masks v (slice p.dropped) = rows p.dropped)
    (table : c.kept = fun d => DriverComdatPrep.kept (rows d)) :
    ∀ a, (observe v k r).bind pop = .ok a →
      (observe v k r).kept a = c.kept p.dropped := by
  intro a ok
  change (fun f s => !(discarded v (k.read a) f s)) = _
  rw [payload p site comdat a ok,lookup,copy,table]

#print axioms lookup
#print axioms preserved
#print axioms payload
#print axioms kept
end LinkReference.Equivalence.DriverKeptGate
