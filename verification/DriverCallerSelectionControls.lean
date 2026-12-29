import DriverCallerSelection

/-! Check order and binding on arbitrary surrounding disks. -/
namespace LinkReference.Equivalence.DriverCallerSelectionControls
open DriverCallerSelection DriverProductionObserve DriverProductionRoot
open DriverFreshExits (argv)
open DriverPositiveExample.PC (first)
set_option maxRecDepth 16384

variable {T : LinkRoutes.Types} {ε G P R D L : Type}
  {r : Native T ε G P R D L} {fs : CoreLink.Files} {g : G} {pop : P}
  {a : R} {x : T.Settings} {f : Front T} {tail : LinkRoutes.Calls T}
  {command : CoreLink.Files → List String → Option (T.Settings × List String)}
  {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
  {stamp : Nat → T.Object → T.Object}

/-- Even if both local parses return the same object, their indices
are fixed at the two calls to stamp. -/
theorem sameObject (reads : DriverScopeDisk.Reads fs .caller)
    (intake : Intake r (eagerFront command parse stamp) fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    {u : T.Object} (one : parse (r.settings g) 0 "a.o" first = some u)
    (two : parse (r.settings g) 1 "b.o" LinkShared.second = some u)
    (distinct : stamp 0 u ≠ stamp 1 u) :
    r.objects pop = [stamp 0 u,stamp 1 u] ∧ r.objects pop ≠ [stamp 1 u,stamp 0 u] := by
  obtain ⟨v,w,h,k,_,eq⟩ := stamped reads intake opened loaded
  cases Option.some.inj (one.symm.trans h)
  cases Option.some.inj (two.symm.trans k)
  exact ⟨eq,fun rev => distinct (List.cons.inj (eq.symm.trans rev)).1⟩

/-- Replacing the pre-diagnostic binding by a changed post-binding
invalidates the selection even if files and the live mask agree. -/
theorem changedBinding (intake : Intake r f fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    {p : DriverProductionObserve.Prepared (calls f tail) (r.settings g) (r.objects pop)}
    (gates : Gates r pop p) (bound : r.bind pop = .ok a)
    {d : D} (changed : r.binding a ≠ r.postBinding d) :
    LinkRoutes.Stage.inputs (calls (projected r intake.raw f) tail) fs argv ≠
      some { selected r g pop a with binding := r.postBinding d } := by
  rw [DriverCallerSelection.inputs intake opened loaded gates bound]
  exact fun eq => changed (congrArg LinkRoutes.Program.binding (Option.some.inj eq))

#print axioms sameObject
#print axioms changedBinding
end LinkReference.Equivalence.DriverCallerSelectionControls
