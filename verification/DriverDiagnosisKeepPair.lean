import DriverDiagnosisKeep
import DriverCallerSelection

/-! Positive two-read scope. Keep the native gates and the exact
objects with their eager origin updates for the checked continuation. -/
namespace LinkReference.Equivalence.DriverDiagnosisKeep
open DriverProductionObserve DriverProductionRoot
open DriverCallerSelection (eagerFront)
open DriverFreshExits (argv)
open DriverPositiveExample.PC (first)
open CoreLink (Files)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : LinkRoutes.Types} {ε G P R Z L Global Row Id Converted : Type}
  (v : Fields R Z Global Row Id Converted (between T).types.Binding)
  {r : Native T ε G P R (Stored P R Z) L}
  {fs : Files} {g : G} {pop : P} {x : T.Settings}
  {command : Files → List String → Option (T.Settings × List String)}
  {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
  {stamp : Nat → T.Object → T.Object} {tail : LinkRoutes.Calls T}
  {p : DriverProductionObserve.Prepared (calls (eagerFront command parse stamp) tail)
    (r.settings g) (r.objects pop)}
  {a j : R} {d : Stored P R Z} {z : Z} {back : Z → Z}

/-- Output.objects alone needs no conditions on the global edits.
In particular two equal parsed objects still occupy their own slots. -/
theorem objects (reads : DriverScopeDisk.Reads fs .caller)
    (intake : Intake r (eagerFront command parse stamp) fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    (packed : r.bind pop = .ok j)
    (returned : r.diagnose pop j = .ok ⟨pop,j,z,back⟩)
    (bound : r.bind pop = .ok a) (ok : r.diagnose pop a = .ok d) :
    let n := install v r
    n.postObjects d = r.objects pop ∧
      ∃ u w, parse (r.settings g) 0 "a.o" first = some u ∧
        parse (r.settings g) 1 "b.o" LinkShared.second = some w ∧
        n.postObjects d = [stamp 0 u,stamp 1 w] := by
  obtain ⟨_,_,same,_⟩ := stored v r packed returned bound ok
  obtain ⟨u,w,left,right,_,pair⟩ := DriverCallerSelection.stamped reads intake opened loaded
  exact ⟨same,u,w,left,right,same.trans pair⟩

/-- Instantiate the native carrier once, including on disks with extra
files. Stage.inputs now returns precisely the program read after diagnosis.
This uses no successful checked, plan, assignment or image premise. -/
theorem pair {initial : Option Z} {post : Z → Option Z} {live : Nat → Nat → Bool}
    (reads : DriverScopeDisk.Reads fs .caller)
    (intake : Intake r (eagerFront command parse stamp) fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    (delivery : Gates r pop p ∧ r.bind pop = .ok j ∧ r.binding j = v.read j (v.res j) ∧
      r.kept j = live ∧ r.diagnose pop j = .ok ⟨pop,j,z,back⟩ ∧
      r.finish pop = r.checked ⟨pop,j,z,back⟩)
    (continued : initial = some (v.res j)) (arrives : initial.bind post = some z)
    (ordinary : post (v.res j) = some (v.res j))
    (bound : r.bind pop = .ok a) (ok : r.diagnose pop a = .ok d) :
    let n := install v r
    let f := DriverCallerSelection.projected r intake.raw (eagerFront command parse stamp)
    Gates n pop p ∧ n.postBinding d = n.binding a ∧ n.postObjects d = n.objects pop ∧
      n.run fs argv = n.checked d ∧
      LinkRoutes.Stage.inputs (calls f tail) fs argv =
        some ⟨n.settings g,n.postObjects d,n.postBinding d,n.kept a⟩ ∧
      tail.undefined (n.settings g) (n.postObjects d) (n.postBinding d) (n.kept a) = some () ∧
      ∃ u w, parse (r.settings g) 0 "a.o" first = some u ∧
        parse (r.settings g) 1 "b.o" LinkShared.second = some w ∧
        n.postObjects d = [stamp 0 u,stamp 1 w] := by
  obtain ⟨gs,binding,files,_,_,finish,_,guard⟩ :=
    output v r delivery continued arrives ordinary bound ok
  obtain ⟨_,rows⟩ := objects v reads intake opened loaded delivery.2.1
    delivery.2.2.2.2.1 bound ok
  have entry : Entry r fs argv g pop :=
    ⟨intake.run,opened,intake.expanded g opened,loaded⟩
  refine ⟨gs,binding,files,entry.result.trans finish,?_,guard,rows⟩
  rw [files,binding]
  exact DriverCallerSelection.inputs intake opened loaded delivery.1 bound

#print axioms objects
#print axioms pair
end LinkReference.Equivalence.DriverDiagnosisKeep
