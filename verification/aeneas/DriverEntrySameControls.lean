import DriverEntrySame
import DriverEntryTransportControls

/-! Concrete changes to setup and the implicit view, keeping the same
stripped caller, expansion and successful load. -/
namespace LinkReference.Equivalence.DriverEntrySame.Controls
open CoreLink (Files)
open DriverScopeDisk (overlay overlayReads Reads)
open DriverProductionObserve (Native Entry)
open DriverFreshExits (argv)
open DriverEntryTransport (caller aux)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] DriverDriveSites.callFull DriverDriveSites.callExpanded

private def clean := overlay {read := fun _ => none} .caller
private def occupied := overlay {read := fun _ => some "old".toUTF8} .caller

private def leaves : DriverDriveSites.Aux String Unit where
  setup d _ := if (d.read "out").isSome then .error "occupied" else .ok ()
  implicitArgs _ := .error "implicit"
  member _ := .error "member"
  quotes _ := false
  context := id

private def ops : DriverMemberEntry.Ops String (DriverProductionRoot.Raw Nat) :=
  ⟨some 3,fun xs => some (xs.head?.map fun _ => (62,false)),
    fun _ h => if h = some (62,false) then some 32 else none,
    fun _ => some (.ok ())⟩

private def units (_ : Unit) : DriverProductionRoot.Inputs Nat :=
  [⟨"a.o",DriverScopeDisk.first .caller,0⟩,⟨"b.o",LinkShared.second,1⟩]

private def state (scripts : List Unit) (_ : Unit) :
    DriverDriveImplicit.Entry Unit Unit Nat Unit Unit :=
  ⟨(),(),none,none,scripts,[0,1],[0,1],
    ((DriverScopeDisk.first .caller).size + LinkShared.second.size).toUInt64,none,(),none⟩

private def types : LinkRoutes.Types :=
  ⟨Unit,Unit,Unit,Unit,Unit,Nat,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
    Unit,Unit,Unit,Unit,Unit⟩

private def installed (scripts : List Unit) :=
  aux (T := types) leaves ops units (state scripts)

theorem stale :
    (installed []).implicitArgs () = .ok () ∧
    (installed [()]).implicitArgs () = .error "implicit" ∧
    (installed []).member () = .ok () := by
  exact ⟨DriverDriveImplicit.implicitArgs
    {leaves with member := DriverMemberEntry.member ops units leaves.member}
    (state []) () ⟨rfl,rfl,rfl⟩,rfl,rfl⟩

/-- The unused downstream registers can be arbitrary. Setup inspects an
unrelated file. Reusing its successful return would predict the wrong
result even with constant expansion, load and finish. -/
theorem output {R D L : Type}
    (base : Native types String Unit Unit R D L) :
    let r := {base with
      expand := fun _ _ => .ok ()
      load := fun _ => .ok ()
      finish := fun _ => .ok ByteArray.empty}
    let c := caller r none id (installed []) id
    Reads clean .caller ∧ Reads occupied .caller ∧
    c.run clean argv = .ok ByteArray.empty ∧ c.run occupied argv = .error "occupied" ∧
    ¬Entry (DriverDiskCommand.atDisk c occupied) occupied argv () () := by
  intro r c
  have read : Reads clean .caller := overlayReads _ _
  have ok := DriverEntryTransport.site r none id (installed []) id (fs := clean) (g := ()) (pop := ())
    rfl rfl ⟨stale.1,stale.2.2⟩ rfl ⟨rfl,.caller,read⟩
  exact ⟨read,overlayReads _ _,ok.result,DriverEntryTransport.Controls.early
    r none id (installed []) id (fs := occupied) (g := ()) (pop := ()) (e := "occupied")
    rfl ⟨_,rfl⟩⟩

#print axioms stale
#print axioms output
end LinkReference.Equivalence.DriverEntrySame.Controls
