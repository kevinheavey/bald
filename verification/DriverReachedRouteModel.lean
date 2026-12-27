import DriverReachedRouteRaw
import DriverReachedRouteSchedules
import DriverGnuDomainPositive

/-! A single model for the three snapshots. Real object reads, regular
offers, collision and undefined checks, but an inert writer. The model
returns zero bytes on success. This is a control for the driver relation. -/
namespace LinkReference.Equivalence.DriverReachedRoute.Model
open CoreLink (Files)
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverGnuDomain DriverUnifiedScope DriverPositiveExample
open DriverRouteEvidence.Witness (args)
open DriverWitness (mix passes)
open DriverPairRefuseTrace (ready prefixCalls)
open DriverTwicePair (rows walk)
open DriverTwicePair.Model (types)
open DriverGnuDomain.MissingPair.Direct (calls selected offers)
open SystemExample (b)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Recover executable replay from an existing stage derivation. -/
theorem replay_of_does {i : Between} {c : Calls i.types} {fs xs s as t}
    {m : Nat → List Stores → ByteArray} (run : Does c m fs xs s as t) :
    replay c m fs xs as s = some t := by
  induction run with
  | nil => rfl
  | @returned s t e call as step _ ih =>
    change (act c m fs xs s call).bind (fun u => u.bind (replay c m fs xs as)) = some e
    rw [step]
    exact ih
  | @failed s e call as step _ ih =>
    change (match act c m fs xs s call with
      | some none => replay c m fs xs as s
      | _ => none) = some e
    rw [step]
    exact ih
  | foreign _ ih => exact ih

private theorem duplicate :
    ∃ s, replay calls mix Clash.files args DriverPairRefuseTrace.trace (start calls) = some s ∧
      s.binding = none := by
  have h : DriverPairRefuseTrace.Prepared calls Clash.files args () ["a.o","b.o"]
      [("a.o",LinkShared.second),("b.o",LinkShared.second)] [Clash.a,b] () (rows [Clash.a,b]) :=
    ⟨rfl,rfl,DriverTwicePair.Model.parsed false,rfl,rfl⟩
  have fail : calls.bind () [Clash.a,b] () (walk false (rows [Clash.a,b])) = none := by
    change (if DriverTwicePair.clean (rows [Clash.a,b]) (walk false (rows [Clash.a,b])) then
      some (walk false (rows [Clash.a,b])) else none) = none
    rw [DriverTwicePair.observed]
    rfl
  exact ⟨_,replay_of_does (h.failure mix (k := ()) rfl fail).1,rfl⟩

private theorem success :
    ∃ s, replay calls mix PC.files args passes (start calls) = some s ∧ s.out = some ByteArray.empty := by
  let raw := [("a.o",PC.first),("b.o",LinkShared.second)]
  have h : DriverPairRefuseTrace.Prepared calls PC.files args () ["a.o","b.o"] raw [PC.a,b] () offers :=
    ⟨rfl,rfl,DriverTwicePair.Model.pc_parsed,rfl,congrArg some DriverTwicePair.Model.callerRows⟩
  let s := ready calls () ["a.o","b.o"] raw [PC.a,b] () offers ()
  let t := {s with binding := some (selected PC.a).binding}
  let u := {t with live := some (selected PC.a).live}
  let v := {u with checked := some ()}
  have bound : act calls mix PC.files args s .bind = some (some t) := by
    change some ((if DriverTwicePair.clean (rows [PC.a,b]) (selected PC.a).binding then
      some (selected PC.a).binding else none).bind
      fun w => some {s with binding := some w}) = some (some t)
    rw [DriverTwicePair.Model.callerRows]
    rfl
  have checked : act calls mix PC.files args u .undefined = some (some v) := by
    have ok : calls.undefined () [PC.a,b] (selected PC.a).binding (selected PC.a).live =
        some () := by
      change (if ((MissingPair.Direct.rowsOf (selected PC.a)).errors
        (MissingPair.Direct.liveOf (selected PC.a))).isEmpty then some () else none) = some ()
      rw [MissingPair.Direct.controls.2.2.2]
      rfl
    change some ((calls.undefined () [PC.a,b] (selected PC.a).binding (selected PC.a).live).bind
      fun k => some {u with checked := some k}) = some (some v)
    rw [ok]
    rfl
  have rest : ∃ w, replay calls mix PC.files args (passes.drop 10) v = some w ∧
      w.out = some ByteArray.empty := ⟨_,rfl,rfl⟩
  obtain ⟨w,done,out⟩ := rest
  refine ⟨w,replay_of_does ?_,out⟩
  exact DriverPairRefuseTrace.append mix (as := prefixCalls)
    (bs := .call .bind true :: .call .keepAll true :: .call .undefined true :: passes.drop 10)
    (h.execute mix (k := ()) rfl) (.returned bound (.returned (t := u) rfl
      (.returned checked (replay_sound done))))

def schedule : InputKind → Bool × List (Atom Call)
  | .caller => (true,passes)
  | .repeated => (false,DriverPairRefuseTrace.trace)
  | .renamed => (false,MissingPair.Direct.trace)

/-- This includes the renamed call independently of the opaque reference
archive walker. Both failure traces have all prerequisites present. -/
theorem runs (k : InputKind) :
    Returns Schedules.words .link (schedule k).1 (schedule k).2 ∧
    ∃ s, replay calls mix (snapshot k) args (schedule k).2 (start calls) = some s ∧
      (if (schedule k).1 then s.out else none) =
        (if k = .caller then some ByteArray.empty else none) := by
  cases k with
  | caller => exact ⟨Schedules.success,success⟩
  | repeated =>
    obtain ⟨s,run,_⟩ := duplicate
    exact ⟨Schedules.duplicate,s,run,rfl⟩
  | renamed =>
    obtain ⟨s,run,_⟩ := MissingPair.Direct.executes
    exact ⟨Schedules.missing,s,replay_of_does run,rfl⟩

/-- Compute the model's answer by the stage pipeline. Its equality with
the scheduled answer follows from the table theorem. -/
theorem results (k : InputKind) :
    Stage.link calls (snapshot k) args =
      (if k = .caller then some ByteArray.empty else none) := by
  obtain ⟨⟨n,route⟩,s,run,out⟩ := runs k
  obtain ⟨valid,clean⟩ := lift (accounts_route (Witness.accounted True)) route
  obtain ⟨good,bad⟩ := LinkRoutes.driver (MissingPair.Direct.faithful _ _)
    DriverWitness.together.2.2.1 ⟨n,valid⟩ (replay_sound run)
  rw [← out]
  cases eq : (schedule k).1 with
  | false => exact bad eq (clean trivial)
  | true =>
    obtain ⟨_,one,two⟩ := good eq
    exact two.trans one.symm

theorem drives : DrivesFor calls inv mix Scope (Stage.link calls) := by
  apply Raw.drivesFor (fun _ _ h => raw h)
  intro fs strip ps here reached
  let groups := DriverGuardBound.rows fs ps
  let d := DriverGuardBound.checks fs ps none none
  refine ⟨d,groups,List.Subset.refl _,?_⟩
  unfold Observed
  rw [Raw.settled (raw here) reached d (groups := groups) (List.Subset.refl _)]
  have same : fs = snapshot (classify fs) := (partition here _).mp rfl
  generalize classify fs = k at same
  rw [same]
  have eq : argv strip ps = args := (casesOf _ _).mp here |>.1
  rw [eq]
  obtain ⟨valid,s,run,out⟩ := runs k
  exact ⟨_,_,_,s,Witness.accounted _,valid,run,(results k).trans out.symm⟩

theorem nonvacuous :
    (∃ j o, Reached inv PC.files args j o) ∧ referenceFor inv PC.files args = some PC.own ∧
    (∃ j o, Reached inv Clash.files args j o) ∧ referenceFor inv Clash.files args = none ∧
    referenceFor inv MissingPair.files args = none ∧
    (MissingPair.NoMembers → ∃ j o, Reached inv MissingPair.files args j o) :=
  ⟨ofAsk PC.bfd.1,PC.bfd.2.1,ofClash Clash.clashes,reference_clashes_for Clash.clashes,
    MissingPair.refused,fun direct => ofClash (MissingPair.clash direct)⟩

#print axioms replay_of_does
#print axioms runs
#print axioms results
#print axioms drives
#print axioms nonvacuous
end LinkReference.Equivalence.DriverReachedRoute.Model
