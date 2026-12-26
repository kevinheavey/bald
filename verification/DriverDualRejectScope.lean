import DriverDualReject

/-! Raw witnesses for both failure stages and for passage to layout.
The scope enumeration is used only in the coverage proof. -/
namespace LinkReference.Equivalence.DriverDualReject
open CoreLink LinkRoutes DriverGnuDomain DriverTwicePair DriverPositiveExample
open DriverUnifiedScope (Scope casesOf renamedParsed sameOffers)
open DriverRouteEvidence.Witness (args)
open SystemExample (b)
open MissingPair.Direct (calls offers)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem repeated :
    Ideal.objects calls Clash.files args = some [Clash.a,b] ∧
    (candidate [Clash.a,b]).binding "f" = ⟨.strong,some (0,1),true⟩ ∧
    Stage.inputs calls Clash.files args = none ∧
    run Clash.files args = some .duplicate ∧
    (driven calls).link Clash.files args = none := by
  have read : Ideal.objects calls Clash.files args = some [Clash.a,b] := Model.parsed false
  have bad : clean (rows [Clash.a,b]) (candidate [Clash.a,b]).binding = false := by
    unfold candidate
    erw [DriverTwicePair.observed]
    rfl
  have out : run Clash.files args = some .duplicate := by
    erw [run,read,Option.map_some]
    dsimp only [resolve]
    erw [bad]; rfl
  refine ⟨read,?_,?_,out,?_⟩
  · unfold candidate
    erw [DriverTwicePair.observed]
    rfl
  · erw [selected read,bad]; rfl
  · erw [driven_eq,out]; rfl

private theorem caller {fs : Files} {u : SystemLink.ObjectFile}
    (read : Ideal.objects calls fs args = some [u,b])
    (rs : rows [u,b] = offers) :
    Stage.inputs calls fs args = some (MissingPair.Direct.selected u) ∧
    run fs args = some (if (errors (MissingPair.Direct.selected u)).isEmpty then
      .ready (MissingPair.Direct.selected u)
      else .missing (MissingPair.Direct.selected u) (errors (MissingPair.Direct.selected u))) := by
  have eq : candidate [u,b] = MissingPair.Direct.selected u := by
    unfold candidate
    erw [rs]
    rfl
  have good : clean offers (MissingPair.Direct.selected u).binding = true := rfl
  constructor
  · erw [selected read,eq,rs,good]; rfl
  · erw [run,read,Option.map_some]
    dsimp only [resolve]
    erw [eq,rs,good]; rfl

theorem renamed :
    Stage.inputs calls MissingPair.files args = some (MissingPair.Direct.selected MissingPair.a) ∧
    run MissingPair.files args = some (.missing (MissingPair.Direct.selected MissingPair.a) [1]) ∧
    (driven calls).link MissingPair.files args = none := by
  have read : Ideal.objects calls MissingPair.files args = some [MissingPair.a,b] := renamedParsed
  obtain ⟨sel,out⟩ := caller read (sameOffers.trans Model.callerRows)
  have ids : errors (MissingPair.Direct.selected MissingPair.a) = [1] :=
    MissingPair.Direct.controls.1
  rw [ids] at out
  refine ⟨sel,out,?_⟩
  rw [driven_eq,out]; rfl

theorem positive :
    Stage.inputs calls PC.files args = some (MissingPair.Direct.selected PC.a) ∧
    run PC.files args = some (.ready (MissingPair.Direct.selected PC.a)) ∧
    (driven calls).link PC.files args = some (zeros 0) := by
  have read : Ideal.objects calls PC.files args = some [PC.a,b] := Model.pc_parsed
  obtain ⟨sel,out⟩ := caller read Model.callerRows
  have ids : errors (MissingPair.Direct.selected PC.a) = [] :=
    MissingPair.Direct.controls.2.2.2
  rw [ids] at out
  refine ⟨sel,out,?_⟩
  rw [driven_eq,out]; rfl

/-- In this pair the reported ID is the live PC32 use of g. -/
theorem unresolved :
    ∃ p, run MissingPair.files args = some (.missing p [1]) ∧
      MissingPair.Direct.liveOf p = [(0,MissingPair.use)] ∧
      (MissingPair.Direct.rowsOf p).lookup 0 MissingPair.use.symbol = some 1 ∧
      (MissingPair.Direct.rowsOf p).globals[1]? = some ⟨"g",0,true,1,0⟩ := by
  obtain ⟨table,_,_,lookup,live⟩ := MissingPair.Direct.observedRows
  exact ⟨_,renamed.2.1,live,lookup,by rw [table]; rfl⟩

theorem nonvacuous :
    (∃ fs, Scope fs args ∧ run fs args = some .duplicate) ∧
    (∃ fs p, Scope fs args ∧ run fs args = some (.missing p [1])) ∧
    (∃ fs p, Scope fs args ∧ run fs args = some (.ready p)) :=
  ⟨⟨_,DriverUnifiedScope.inhabited .repeated,repeated.2.2.2.1⟩,
   ⟨_,_,DriverUnifiedScope.inhabited .renamed,renamed.2.1⟩,
   ⟨_,_,DriverUnifiedScope.inhabited .caller,positive.2.1⟩⟩

/-- Exhaustion of the raw scope, including the stage of each refusal. -/
theorem coverage {fs xs} (h : Scope fs xs) :
    Domain fs xs ∧
    ((Stage.inputs calls fs xs = none ∧ run fs xs = some .duplicate) ∨
     (∃ p, Stage.inputs calls fs xs = some p ∧ run fs xs = some (.missing p [1])) ∨
     (∃ p, Stage.inputs calls fs xs = some p ∧ run fs xs = some (.ready p))) := by
  refine ⟨DriverUnifiedScope.raw h,?_⟩
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · exact .inr (.inr ⟨_,positive.1,positive.2.1⟩)
  · exact .inl ⟨repeated.2.2.1,repeated.2.2.2.1⟩
  · exact .inr (.inl ⟨_,renamed.1,renamed.2.1⟩)

#print axioms repeated
#print axioms renamed
#print axioms positive
#print axioms unresolved
#print axioms nonvacuous
#print axioms coverage
end LinkReference.Equivalence.DriverDualReject
