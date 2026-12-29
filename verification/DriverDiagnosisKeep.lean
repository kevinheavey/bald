import DriverProductionObserveCalls

/-! The successful Carrier.store of DriverSuccessGates, independent of
the generated crate parameters. Use R = Job, pack = fun _ j => j,
unpack = some, Z = Res and store = Stored.mk. Keep both the returned
resolution and its backward function available to checked. -/
namespace LinkReference.Equivalence.DriverDiagnosisKeep
open DriverProductionObserve
open LinkRoutes (Types Calls)

structure Stored (P R Z : Type) where
  population : P
  job : R
  after : Z
  back : Z → Z

/-- Instantiate with Job.res, the two vector values, DriverSuccessGates.row,
the per-file vector value, dropped of Job.args.discarded and BaldStage.Binding.mk.
The mask is owned by the job. Neither table is read from the old job on return. -/
structure Fields (R Z Global Row Id Converted Binding : Type) where
  res : R → Z
  globals : Z → List Global
  fileGlobals : Z → List Row
  convert : Global → Converted
  ids : Row → List Id
  dropped : R → Nat → Nat → Bool
  make : List Converted → List (List Id) → (Nat → Nat → Bool) → Binding

variable {T : Types} {ε G P R Z L Global Row Id Converted B : Type}

def Fields.read (v : Fields R Z Global Row Id Converted B) (j : R) (z : Z) : B :=
  v.make ((v.globals z).map v.convert) ((v.fileGlobals z).map v.ids) (v.dropped j)

variable (v : Fields R Z Global Row Id Converted T.Binding)
  (r : Sites T ε G P R (Stored P R Z) L)

/-- Only the two readers change. In particular the diagnosed value
still has to come from the caller's own native diagnoseAt. -/
def install : Sites T ε G P R (Stored P R Z) L :=
  { r with
    postBinding := fun d => v.read d.job d.after
    postObjects := fun d => r.objects d.population }

variable {pop : P} {j a : R} {z : Z} {back : Z → Z} {d : Stored P R Z}

/-- No assumption about aliasing, restoration, or the effect of the
backward function is needed for the shared population. Compare the
actual two returns with the pack and store equations of Delivered. -/
theorem stored (packed : r.bind pop = .ok j)
    (returned : r.diagnose pop j = .ok ⟨pop,j,z,back⟩)
    (bound : r.bind pop = .ok a) (ok : r.diagnose pop a = .ok d) :
    a = j ∧ d = ⟨pop,j,z,back⟩ ∧ (install v r).postObjects d = r.objects pop ∧
    (install v r).postBinding d = v.read j z := by
  cases Except.ok.inj (packed.symm.trans bound)
  cases Except.ok.inj (returned.symm.trans ok)
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The continued and arrives fields of DriverDiagnosedBinder.Return
use the same closure result. Pass post q j for post and the second conjunct
of DriverAliasLater.onProgram for ordinary. That projection
requires the GNU feature bits, alias export, absent script, machine,
no COMMON, executable and GC facts for this very job. -/
theorem reached {initial : Option Z} {post : Z → Option Z} {before : Z}
    (continued : initial = some before) (arrives : initial.bind post = some z)
    (ordinary : post before = some before) : z = before := by
  rw [continued,Option.bind_some,ordinary] at arrives
  exact (Option.some.inj arrives).symm

variable {c : Calls T} {x : T.Settings} {p : Prepared c x (r.objects pop)}

/-- The conjunction is DriverSuccessGates.Delivered at this carrier.
The original binding equation is its third field. No equation about
either post reader, checked success, or equality of jobs is required. -/
theorem output {initial : Option Z} {post : Z → Option Z} {live : Nat → Nat → Bool}
    (delivery : Gates r pop p ∧ r.bind pop = .ok j ∧ r.binding j = v.read j (v.res j) ∧
      r.kept j = live ∧ r.diagnose pop j = .ok ⟨pop,j,z,back⟩ ∧
      r.finish pop = r.checked ⟨pop,j,z,back⟩)
    (continued : initial = some (v.res j)) (arrives : initial.bind post = some z)
    (ordinary : post (v.res j) = some (v.res j))
    (bound : r.bind pop = .ok a) (ok : r.diagnose pop a = .ok d) :
    let n := install v r
    Gates n pop p ∧ n.postBinding d = n.binding a ∧ n.postObjects d = r.objects pop ∧
      d.after = v.res a ∧ d.back = back ∧ n.finish pop = n.checked d ∧
      c.bind x (n.postObjects d) p.dropped p.winners = some (n.postBinding d) ∧
      c.undefined x (n.postObjects d) (n.postBinding d) (n.kept a) = some () := by
  obtain ⟨g,packed,view,_,returned,finish⟩ := delivery
  obtain ⟨rfl,rfl,objects,read⟩ := stored v r packed returned bound ok
  have same := reached continued arrives ordinary
  subst z
  rw [← view] at read
  refine ⟨⟨g.globals,g.comdat,g.winners,g.classify,g.kept,g.finish,g.bind,g.bound,g.diagnose⟩,
    read,objects,rfl,rfl,finish,?_,?_⟩
  · rw [objects,read,g.bind,packed]
    rfl
  · have guard := g.diagnose _ packed
    rw [returned] at guard
    rw [objects,read]
    change c.undefined x _ _ (r.kept _) = _
    rw [g.kept _ packed]
    exact guard

#print axioms stored
#print axioms reached
#print axioms output
end LinkReference.Equivalence.DriverDiagnosisKeep
