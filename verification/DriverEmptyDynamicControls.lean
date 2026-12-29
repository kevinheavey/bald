import DriverEmptyDynamicInstall
import DriverEmptyDynamicOutput

namespace LinkReference.Equivalence.DriverEmptyDynamic.Controls
open LinkRoutes DriverProductionObserve.WriterShortcut DriverAppliedJobs

private def probe (serial : Bool) (m : Fields Unit Unit Unit) :
    Capture Unit Unit Unit Unit ByteArray Nat Unit :=
  ⟨m,serial,⟨id,fun _ z => (.error 5,z.push 42),id⟩,()⟩

private def bare : Fields Unit Unit Unit := ⟨none,none,none,none⟩
private def frame := {bare with eh_sec := some ()}

-- A failing content callback that mutated the slice still doesn't dispatch.
example : scheduled (probe true bare) (zeros 1) = some (false,false) := rfl
example : scheduled (probe true frame) (zeros 1) = some (true,true) := rfl
example : scheduled (probe false frame) (zeros 1) = some (false,true) := rfl
example : scheduled (probe false {bare with info := some ()}) (zeros 1) =
    some (true,false) := rfl
example : scheduled (probe false {bare with ifunc_sections := some ()}) (zeros 1) =
    some (true,false) := rfl
example : scheduled (probe false {bare with interp_phdr := some ()}) (zeros 1) =
    some (true,false) := rfl
example : scheduled (probe false {frame with interp_phdr := some ()}) (zeros 1) =
    some (true,true) := rfl

private def phantom : List Stores := [[],[(0,0)],[],[],[]]
private def extra : List (Option Nat) := [some 1,some 0,some 1,some 2,some 3,some 4]

/-- The extra zero store is invisible. The serial frame join has room
for it, the parallel frame join does not. Neither does the shortcut. -/
theorem invisible :
    Runs phantom (probe true frame) (zeros 1) ∧
    ¬ Runs phantom (probe false frame) (zeros 1) ∧
    ¬ Runs phantom (probe true bare) (zeros 1) := by
  have excludes (v : Capture Unit Unit Unit Unit ByteArray Nat Unit) (b : Bool)
      (h : scheduled v (zeros 1) = some (false,b)) : ¬ Runs phantom v (zeros 1) := by
    rintro ⟨arms,n,ts,es,out,eq,perm,ok⟩
    cases Option.some.inj (h.symm.trans eq)
    have short : (ts.filterMap id).count 1 ≤ ([(0,0)] : Stores).length := by
      rw [perm.count_eq]
      simp [tickets,List.count_replicate]
    rw [insufficient (i := 1) (w := [(0,0)]) rfl short] at ok
    contradiction
  refine ⟨⟨(true,true),⟨0,1,0,0,0⟩,extra,
    [(1,some (0,0)),(0,none),(1,none),(2,none),(3,none),(4,none)],zeros 1,
    rfl,List.Perm.refl _,?_⟩,excludes _ true rfl,excludes _ false rfl⟩
  rfl

#print axioms invisible
end LinkReference.Equivalence.DriverEmptyDynamic.Controls
