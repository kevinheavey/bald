import DriverMissRefuseTrace

/-! The actual input bytes and selected rows of the direct pair. The
suffix of these Calls is inert. Success with the check disabled only
isolates a failure in this model, and says nothing about a usable ELF. -/
namespace LinkReference.Equivalence.DriverMissRefuseTrace
open LinkRoutes LinkSchedule DriverGnuDomain DriverGnuDomain.MissingPair
open DriverGnuDomain.MissingPair.Direct
open DriverWitness (mix)
open DriverRouteEvidence.Witness (args)
open DriverTwicePair.Model (types)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem classified : (Ideal.classes calls files args).isSome = true := by
  obtain ⟨⟨_,cmd⟩,objs,_,_⟩ := known selects
  simp only [Ideal.classes,Ideal.dropped,cmd,objs]
  rfl

/-- Diagnostic ID 1 comes from the selected global rows, independently
of reference key numbering. The same state witnesses the failed call
and the end of the table path. -/
theorem liveRun :
    ∃ s, (rowsOf (selected a)).lookup 0 use.symbol = some 1 ∧
      1 ∈ (rowsOf (selected a)).errors (liveOf (selected a)) ∧
      AtCheck (selected a) s ∧ act calls mix files args s .undefined = some none ∧
      Returns LinkRoutes.table .link false trace ∧ .foreign ∉ trace ∧
      Does calls mix files args (start calls) trace s := by
  obtain ⟨fit,track,kept⟩ := checks.select _ selects
  obtain ⟨id,s,key,bad,rest⟩ := diagnosed mix selects rfl classified rooted lacks fit track kept
    (checks.pass _)
  change (rowsOf (selected a)).lookup code.file use.symbol = some id at key
  rw [site.1,observedRows.2.2.2.1] at key
  cases Option.some.inj key
  exact ⟨s,observedRows.2.2.2.1,bad,rest⟩

theorem isolated : (Stage.link (unchecked calls) files args).isSome = true := by
  have same : Stage.inputs (unchecked calls) files args = some (selected a) := selects
  unfold Stage.link
  rw [same]
  rfl

/-- Every result read from an execution is none. No linker or its
response is supplied as a premise. -/
theorem result {r events s} (route : Returns LinkRoutes.table .link r events)
    (run : Does calls mix files args (start calls) events s) :
    r = false ∧ (if r then s.out else none) = none ∧
      (.foreign ∉ events → .call Call.undefined false ∈ events) := by
  obtain ⟨_,_,_,_,_,_,_,witness⟩ := liveRun
  exact allRoutes (faithful _ _) JoinWitness.in_order isolated witness route run

/-- Independent reference refusal and a nonempty set of model runs. -/
theorem pair :
    Domain files args ∧ referenceFor inv files args = none ∧
    ∃ r events s, Returns LinkRoutes.table .link r events ∧
      Does calls mix files args (start calls) events s ∧ .foreign ∉ events ∧
      .call Call.undefined false ∈ events ∧ (if r then s.out else none) = none := by
  obtain ⟨s,_,_,_,_,route,clean,run⟩ := liveRun
  have h := result route run
  exact ⟨member,refused,false,trace,s,route,run,clean,h.2.2 clean,h.2.1⟩

/-- Change only the kept mask. This deliberately drops the rooted
section, so this is a diagnostic control, not a valid GC selection. -/
def discard (f s : Nat) : Bool := !(f == 0 && s == 1)
def dropping := {calls with kept := fun _ => discard}

theorem discarded :
    let x := {selected a with live := discard}
    Stage.inputs dropping files args = some x ∧
    rowsOf x = rowsOf (selected a) ∧ liveOf x = [] ∧
    ∃ s, Does dropping mix files args (start dropping) before s ∧ AtCheck x s ∧
      act dropping mix files args s .undefined = some (some {s with checked := some ()}) ∧
      ¬ ∃ t, Does dropping mix files args (start dropping) trace t := by
  intro x
  obtain ⟨⟨paths,cmd⟩,objs,bound,_⟩ := known selects
  have live : Ideal.live dropping files args = some discard := by
    have cmd' : Ideal.command dropping files args = some ((selected a).settings,paths) := cmd
    have objs' : Ideal.objects dropping files args = some (selected a).files := objs
    have bound' : Ideal.binding dropping files args = some (selected a).binding := bound
    simp only [Ideal.live,Ideal.dropped,cmd',objs',bound']
    rfl
  have sel : Stage.inputs dropping files args = some x :=
    LinkRoutes.program (c := dropping) cmd objs bound live
  obtain ⟨s,run,ready⟩ := reachCheck mix sel rfl classified
  obtain ⟨_,command⟩ := ready.command
  have ok : dropping.undefined x.settings x.files x.binding x.live = some () := by
    change (if ((rowsOf (selected a)).errors (references [a,SystemExample.b] discard)).isEmpty
      then some () else none) = some ()
    unfold discard
    rw [Direct.controls.2.1]
    rfl
  have step : act dropping mix files args s .undefined = some (some {s with checked := some ()}) := by
    simp [act,command,ready.objects,ready.binding,ready.live,ok]
  refine ⟨sel,rfl,rfl,s,run,ready,step,?_⟩
  rintro ⟨_,failed⟩
  cases suffix (bs := [.call Call.undefined false]) run failed with
  | failed bad _ => rw [step] at bad; cases bad

/-- A missing clash carries an ask. Apply the driver's conditional
exclusion even when its execution was obtained via the clash arm. -/
theorem askedMissing {i : Between} {c : Calls i.types} {m invocation on bald fs xs}
    (runs : DrivesFor c invocation m on bald) (here : on fs xs)
    (miss : DriverAuditRefusal.Missing invocation fs xs) :
    ∃ r events s, Returns LinkRoutes.table .link r events ∧
      Does c m fs xs (start c) events s ∧ .foreign ∉ events ∧
      bald fs xs = if r then s.out else none := by
  obtain ⟨p,ask,_,atom,_,reloc,real,lack⟩ := miss
  obtain ⟨r,events,s,route,run,clean,out⟩ :=
    runs fs xs here (.inr (.missing ask atom reloc real lack))
  exact ⟨r,events,s,route,run,clean ⟨p,ask⟩,out⟩

/-- For a driver implementing this model on the pair, the observed
execution itself must contain the failed check. The ask is needed only
to invoke the implementation contract. -/
theorem implementation {on bald} (runs : DrivesFor calls inv mix on bald)
    (here : on files args) (ask : AsksSystemFor inv files args MissingPair.program) :
    bald files args = none ∧ ∃ events s, Returns LinkRoutes.table .link false events ∧
      Does calls mix files args (start calls) events s ∧ .foreign ∉ events ∧
      .call Call.undefined false ∈ events := by
  obtain ⟨r,events,s,route,run,clean,out⟩ := askedMissing runs here
    ⟨_,ask,_,rooted.atom,_,rooted.reloc,rooted.real,lacks⟩
  obtain ⟨rfl,no,failed⟩ := result route run
  exact ⟨out.trans no,events,s,route,run,clean,failed clean⟩

/-- Supply an actual execution even without a proof of the reference
archive exclusion. The linker here is the stage model. -/
theorem singleton : DrivesFor calls inv mix (fun fs xs => fs = files ∧ xs = args)
    (driven (i := types) calls).link := by
  rintro _ _ ⟨rfl,rfl⟩ _
  obtain ⟨s,_,_,_,_,route,clean,run⟩ := liveRun
  exact ⟨false,trace,s,route,run,fun _ => clean,(driven_link calls files args).trans
    ((LinkRoutes.driver (faithful _ _) JoinWitness.in_order route run).2 rfl clean)⟩

#print axioms liveRun
#print axioms isolated
#print axioms result
#print axioms pair
#print axioms discarded
#print axioms askedMissing
#print axioms implementation
#print axioms singleton
end LinkReference.Equivalence.DriverMissRefuseTrace
