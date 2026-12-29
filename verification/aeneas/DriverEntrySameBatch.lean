import DriverExpandStable

/-! Recover the handoff on the representative from the worker comparison
and the returned ExpandedInputs. In particular the group consumed by
load determines the command, both stamped rows and the script vector. -/
namespace LinkReference.Equivalence.DriverEntrySame
open CoreLink (Files)
open DriverProductionObserve (Native paths serialGroups)
open DriverProductionRoot (Front expand)
open DriverCallerSelection (projected)
open DriverDiskCommand (Context Workers)
open DriverExpandStable (Fields Observed operands returned)
open DriverScopeDisk (Reads first)
open DriverFreshExits (argv)
open DriverMemberEntry (pair)
open DriverRouteEvidence.Witness (j1 src o1)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : LinkRoutes.Types} {ε G P R D L Script : Type}
  {r : Native T ε G P R D L} {f : Front T} {fs : Files} {g : G}
  {k : DriverUnifiedScope.InputKind} {settings : Context → T.Settings}
  (view : G → Fields T.Object Script)

abbrev rows (g : G) := (view g).units

theorem batch (read : Reads fs k)
    (w : Workers settings f (rows view) r fs)
    (seen : Observed r f view fs (settings (j1,src,o1)))
    (op : r.expand fs argv = .ok g) :
    (projected r (rows view) f).command fs argv = some (r.settings g,paths) ∧
    expand (projected r (rows view) f) fs (r.settings g) paths = some (rows view g) ∧
    (view g).scripts = [] ∧
    ∃ u v, rows view g = pair k u v ∧
      f.eager (settings (j1,src,o1)) 0 "a.o" (first k) = some u := by
  obtain ⟨u,v,left,right⟩ := operands read w op
  have ret := returned read seen left right
  rw [op] at ret
  have fields : view g = _ := congrArg Prod.snd (Option.some.inj ret)
  have units : rows view g = pair k u v := congrArg Fields.units fields
  refine ⟨?_,?_,congrArg Fields.scripts fields,u,v,units,left⟩
  · simp only [projected,op,Except.toOption,Option.map_some,units]
    rfl
  · have eq := w _ (DriverDiskCommand.prepared read)
    rw [op,serialGroups] at eq
    obtain ⟨xs,run,same⟩ := Option.map_eq_some_iff.mp eq.symm
    have x : settings (j1,src,o1) = r.settings g := congrArg Prod.fst same
    have raw : xs = rows view g := congrArg Prod.snd same
    rw [← x,← raw]
    exact run

#print axioms batch
end LinkReference.Equivalence.DriverEntrySame
