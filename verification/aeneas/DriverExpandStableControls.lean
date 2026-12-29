import DriverExpandStable

/-! Boundary controls for the direct arm and the native representation. -/
namespace LinkReference.Equivalence.DriverExpandStable.Controls
open DriverProductionObserve (Native paths)
open DriverProductionRoot (Front Raw worker)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads first)
open DriverUnifiedScope (InputKind)
open DriverMemberEntry (pair)
open CoreLink (Files)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem repeated {T : LinkRoutes.Types} (a b : T.Object) :
    finish (pair (T := T) .repeated a b) = some
      (⟨pair (T := T) .repeated a b,[0,1],(LinkShared.second.size + LinkShared.second.size).toUInt64,[]⟩ :
        Fields T.Object Unit) :=
  two _ _ (sized .repeated)

/-- A previous script consumed the next rank, or a rank overflows.
Neither case can follow the unchanged One path. -/
theorem rejected :
    place {next := 2049} 2048 = none ∧ place {} (2^32 - 2) = none :=
  by decide +kernel

variable {T : LinkRoutes.Types} {P R D L Script : Type}
  {d : Files} {k : InputKind}

abbrev Batch (T : LinkRoutes.Types) (Script : Type) :=
  T.Settings × Fields T.Object Script

theorem complete (r : Native T Unit (Batch T Script) P R D L) :
    Complete {r with settings := Prod.fst} Prod.snd :=
  fun _ _ eq => eq

/-- Even all four fields plus settings can miss a private bit. -/
theorem hidden (r : Native T Unit (Batch T Script × Bool) P R D L)
    (b : Batch T Script) :
    ¬ Complete {r with settings := fun g => g.1.1} (fun g => g.1.2) := by
  intro h
  have eq := h (a₁ := (b,false)) (a₂ := (b,true)) rfl
  cases eq

/-- Witness the observation with a real two-slot walk. Retry callbacks
fail if called. The front distinguishes the two occurrences by index. -/
theorem reached (r : Native T Unit (Batch T Script) P R D L)
    (x : T.Settings) (u v : T.Object) (read : Reads d k) :
    let front : Front T := ⟨fun _ _ => none,fun _ i _ _ => some (if i = 0 then u else v)⟩
    let native := {r with settings := Prod.fst, expand := fun fs _ => do
      let some a := fs.read "a.o" | throw ()
      let some b := fs.read "b.o" | throw ()
      return (x,⟨[⟨"a.o",a,u⟩,⟨"b.o",b,v⟩],[0,1],(a.size + b.size).toUInt64,[]⟩)}
    Observed native front Prod.snd d x := by
  let c : DriverProductionRoot.Groups.Mutable.Calls Unit Unit Unit (Raw T.Object) :=
    ⟨none,fun _ => false,fun _ _ => .error (),fun _ _ _ _ => .error (),fun _ ds _ => ds⟩
  let one : Fin paths.length → Except Unit (Raw T.Object) := fun i =>
    .ok (if i.val = 0 then ⟨"a.o",first k,u⟩ else ⟨"b.o",LinkShared.second,v⟩)
  let notes := fun (_ : Nat) (_ : Except Unit (Raw T.Object)) => ([] : List (Nat × Unit))
  let step := fun i ds g e => e = DriverProductionRoot.Groups.Mutable.visit
    (DriverProductionRoot.Groups.Mutable.Snapshot.callbacks c notes) i ds g
  refine ⟨Unit,Unit,c,notes,[],one,step,((pair k u v).map Except.ok,[]),rfl,?_,
    fun _ _ _ _ => Iff.rfl,?_,?_⟩
  · rintro ⟨_ | _ | n,h⟩
    · simp [one,worker,paths,read.readA,Except.toOption]
    · simp [one,worker,paths,read.readB,Except.toOption]
    · simp [paths] at h; omega
  · simp only [DriverProductionRoot.Groups.Mutable.Snapshot.snapshot,
      DriverProductionRoot.Groups.Mutable.Snapshot.sorted,List.mergeSort_nil,List.map_nil]
    exact ⟨_,(none,[]),rfl,rfl,_,(none,[]),rfl,rfl,rfl⟩
  · intro rows fields collected done
    have eq : pair k u v = rows := Option.some.inj collected
    subst rows
    cases Option.some.inj ((two (Script := Script) _ _ (sized k)).symm.trans done)
    simp only [read.readA,read.readB]
    rfl

#print axioms repeated
#print axioms rejected
#print axioms complete
#print axioms hidden
#print axioms reached
end LinkReference.Equivalence.DriverExpandStable.Controls
