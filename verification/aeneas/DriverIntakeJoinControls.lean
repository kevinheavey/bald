import DriverIntakeJoinRun
import DriverDriveMemberWitness
import DriverDriveRefusalControls

/-! Exercise the combined leaves against hostile fallbacks. The parser
witness exercises the local projection only, independently of workers
for the three fixed snapshots. -/
namespace LinkReference.Equivalence.DriverIntakeJoin.Controls
open DriverDriveSites DriverProductionRoot
open DriverDriveRefusal (matching)
open DriverFreshExits (argv)
open DriverGnuDomain

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] callFull callExpanded

variable {τ : Type} [bald_output_apply_types.Foreign τ]

def fallback : Aux Nat Unit :=
  ⟨fun _ _ => .ok (),fun _ => .error 1,fun _ => .error 2,fun _ => false,fun _ => 3⟩

def pair (a b : BaldStage.Parsed τ) (_ : Unit) : View τ Nat Nat Nat Nat :=
  ⟨17,23,none,none,[],[6,7],[⟨"a.o",BaldStage.bytesOf a.file.data,a⟩,
    ⟨"b.o",BaldStage.bytesOf b.file.data,b⟩],4096,some 37,41,some "cache"⟩

def combined (a b : BaldStage.Parsed τ) :=
  aux fallback (pair a b) Clash.files id (fun _ => matching)

def trial (a b : BaldStage.Parsed τ) (answer : Answer Nat) : Leaves Nat Unit Unit :=
  let j := combined a b
  ⟨j.setup Clash.files argv,.ok (),j.implicitArgs,j.member,fun _ => .ok (),fun _ => answer,
    j.quotes,j.context⟩

theorem live (a b : BaldStage.Parsed τ) (first : (DriverDriveMember.fields a).1 = 62)
    (answer : Answer Nat) :
    (combined a b).quotes 7 = true ∧ (combined a b).context 7 = 7 ∧
    callFull (trial a b answer) = some (.returned answer) := by
  have q (e : Nat) : (combined a b).quotes e = true := by
    simp only [combined,aux,DriverDriveRefusal.install,DriverDriveRefusal.quoteCases.1,
      Option.isSome_some]
  have c (e : Nat) : (combined a b).context e = e :=
    DriverDriveRefusal.contextEq _ Clash.files id (fun _ => matching)
      (DriverDriveRefusal.ordinary (DriverUnifiedScope.inhabited .repeated)) e
  have args : (trial a b answer).implicitArgs () = .ok () :=
    DriverDriveImplicit.implicitArgs (DriverDriveMember.project fallback (raw (pair a b)))
      (pair a b) () ⟨rfl,rfl,rfl⟩
  have member : (trial a b answer).member () = .ok () :=
    (DriverDriveMember.returned fallback (raw (pair a b)) (g := ())
      (first := ⟨"a.o",BaldStage.bytesOf a.file.data,a⟩)
      (rest := [⟨"b.o",BaldStage.bytesOf b.file.data,b⟩]) rfl first).2.1
  refine ⟨q 7,c 7,?_⟩
  have ready : (trial a b answer).setup = .ok () := rfl
  have expanded : (trial a b answer).inputs = .ok () := rfl
  simp only [fullResult,ready,expanded,args,member,expandedResult]
  change some (Reg.returned (tagged (trial a b answer) answer)) = _
  cases answer with
  | ok => rfl
  | error e =>
    change some (Reg.returned (.error (if (combined a b).quotes e then
      (combined a b).context e else e))) = _
    rw [c,ite_self]

theorem witness (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (base : BaldStage.Parsed τ) (image : ByteArray) :
    ∃ a, callFull (trial a base (.ok image)) = some (.returned (.ok image)) ∧
      callFull (trial a base (.error 7)) = some (.returned (.error 7)) := by
  obtain ⟨_,a,plain,parsed,_⟩ := DriverDriveMember.projected wide par base
    ⟨fun _ _ => .ok (),fun _ => .ok (),Except.ok,fun _ => false,id⟩
  have first := DriverDriveMember.firstMachine bald_input_parse.Sample.layouts plain parsed
  exact ⟨a,(live a base first _).2.2,(live a base first _).2.2⟩

/-- An unexpected script must still reach the original error leaf and
drop the handle before any call to member, even with an x86 head. -/
theorem rejectScript (a b : BaldStage.Parsed τ) (answer : Answer Nat) :
    let j := aux fallback (fun g => {pair a b g with scripts := [()]})
      Clash.files id (fun _ => matching)
    callFull {trial a b answer with implicitArgs := j.implicitArgs, member := j.member} =
      some (.dropped 1) := by
  dsimp only
  rw [fullResult]
  rfl

/-- Moving an unsupported machine to the front cannot use the second
row to obtain a successful append. -/
theorem rejectOrder (a b : BaldStage.Parsed τ)
    (unsupported : (DriverDriveMember.fields b).1 = 21)
    (first : (DriverDriveMember.fields a).1 = 62) :
    (combined a b).member () = .ok () ∧ (combined b a).member () = .error 2 := by
  refine ⟨(DriverDriveMember.returned fallback (raw (pair a b)) (g := ())
    (first := ⟨"a.o",BaldStage.bytesOf a.file.data,a⟩)
    (rest := [⟨"b.o",BaldStage.bytesOf b.file.data,b⟩]) rfl first).2.1,?_⟩
  have bad : DriverDriveMember.call (ε := Nat) (raw (pair b a)) () = none := by
    unfold DriverDriveMember.call DriverDriveMember.Mir.execute
    rw [DriverDriveMember.Mir.beginAt]
    simp only [raw,pair,DriverDriveMember.Mir.head]
    rw [← Prod.eta (DriverDriveMember.fields b),unsupported]
    rfl
  change (DriverDriveMember.project fallback (raw (pair b a))).member () = _
  simp only [DriverDriveMember.project,bad]
  rfl

#print axioms live
#print axioms witness
#print axioms rejectScript
#print axioms rejectOrder
end LinkReference.Equivalence.DriverIntakeJoin.Controls
