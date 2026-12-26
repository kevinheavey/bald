import DriverDirectChooseWitness
import DriverHomePairSelection
import DriverOpenSelect

/-! The two selection obligations at the raw PC32 pair. The model reads strong
definitions and allocated sections from the objects. Its scope here has distinct
paths, unique definitions, no groups and no collection. This is a comparison
with the reference and the route fixture, without a Rust execution premise. -/
namespace LinkReference.Equivalence.DriverDirectChoose
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample
open DriverRouteEvidence.Witness (o1 stages args)
open DriverOpenPair (Raw readInputs)
open DriverNoGrowPair (pair allocated)
open DriverHomePair (report pc32 target)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Fix only the two arguments visible to the selector. In particular,
the named indices are still universally quantified in both clauses. -/
structure ClaimAt (select : Options → List Input → Option Chosen)
    (o : Options) (inputs : List Input) : Prop where
  sound : ∀ named p c, Chosen.Settled o inputs named p → select o inputs = some c →
    ∃ extra, p.allows extra = true ∧ c.Fits (p.grown extra) ∧ c.Within (p.grown extra)
  complete : ∀ named p, Chosen.Settled o inputs named p → (select o inputs).isSome

theorem claim_iff (select : Options → List Input → Option Chosen) :
    Chosen.Claim select ↔ ∀ o inputs, ClaimAt select o inputs :=
  ⟨fun h o inputs => ⟨h.sound o inputs,h.complete o inputs⟩,
   fun h => ⟨fun o inputs => (h o inputs).sound,fun o inputs => (h o inputs).complete⟩⟩

/-- The named indices are recorded after trimming. Neither the exclusions
nor the relocation scan inspect them. -/
theorem renumber {o : Options} {xs : List Input} {ns : List Nat} {p : Selection}
    (h : Chosen.Settled o xs ns p) (ms : List Nat) :
    Chosen.Settled o xs ms {p with named := .ofList ms} := by
  refine ⟨?_,h.2⟩
  have ok := h.1
  unfold Chosen.choose at ok ⊢
  obtain ⟨⟨f,i⟩,settle,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨⟨g,as_⟩,trimmed,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  rw [settle]
  change (trim xs f i).bind _ = _
  rw [trimmed]
  rfl

/-- At a settled input one successful report suffices, since changing
the named indices also leaves the six conditions and coverage unchanged. -/
theorem claimAt_iff {select : Options → List Input → Option Chosen}
    {o : Options} {xs : List Input} {ns : List Nat} {p : Selection}
    (h : Chosen.Settled o xs ns p) :
    ClaimAt select o xs ↔ ∃ c, select o xs = some c ∧
      ∃ extra, p.allows extra = true ∧ c.Fits (p.grown extra) ∧ c.Within (p.grown extra) := by
  constructor
  · intro claim
    have yes := claim.complete ns p h
    cases ok : select o xs with
    | none => rw [ok] at yes; cases yes
    | some c => exact ⟨c,rfl,claim.sound ns p c h ok⟩
  · rintro ⟨c,ok,extra,allowed,fits,coverage⟩
    constructor
    · intro ms q d run chosen
      cases Except.ok.inj (run.1.symm.trans (renumber h ms).1)
      cases Option.some.inj (chosen.symm.trans ok)
      exact ⟨extra,allowed,fits,coverage⟩
    · intro _ _ _
      rw [ok]
      rfl

private def strong (objects : Array ObjectFile) : DriverStrongHome.Binding :=
  ⟨objects, (List.range objects.size).foldl (fun table f =>
    let rows := objects[f]!.symbols
    (List.range rows.size).foldl (fun acc j =>
      let y := rows[j]!
      if y.binding == 1 && (y.location matches .inside _ | .absolute) then
        acc.insert y.name (f,j)
      else acc) table) {}⟩

/-- Count paths and read rows independently of the reference's globals,
atoms and symbol locations. The last strong definition wins in this model. -/
def selectPair (_ : Options) : List Input → Option Chosen
  | [.object a,.object b] =>
    let files := #[a,b]
    let names := Chosen.numbered [a.path,b.path]
    some { files := names, homes := (strong files).homes
           kept := (allocated files).foldr (fun s set => set.insert (names[s.1]!,s.2)) {} }
  | _ => none

theorem selectedPair : selectPair o1 PC.inputs = some report := by
  have names : Chosen.numbered [PC.a.path,SystemExample.b.path] = [("a.o",0),("b.o",0)] := by
    change Chosen.numbered ["a.o","b.o"] = _
    simp [Chosen.numbered,Std.HashMap.getD_insert]
  simp only [PC.inputs,selectPair,names,DriverNoGrowPair.positions]
  rfl

theorem settled :
    Chosen.Settled o1 PC.inputs (System.named PC.inputs PC.fate.link) PC.program :=
  (pairRun (d := PC.files) ⟨rfl,rfl,rfl,rfl⟩ true).2.2.2

theorem pairSettled (named : List Nat) :
    Chosen.Settled o1 PC.inputs named {PC.program with named := .ofList named} :=
  renumber settled named

/-- The model passes all six report conditions and candidate coverage. -/
theorem obligations : ClaimAt selectPair o1 PC.inputs := by
  apply (claimAt_iff settled).mpr
  have unchanged := DriverNoGrowPair.selection.unchanged report DriverNoGrowPair.plain
  refine ⟨report,selectedPair,_,DriverNoGrowPair.selection.allowed report,?_,
    DriverNoGrowPair.selection.within report⟩
  rw [unchanged]
  exact DriverHomePair.fits

/-- The raw route returns the pair whose bytes decode to these very
inputs. The single live PC32 field uses the provider in the second file. -/
theorem pairClaim {d : CoreLink.Files} (raw : Raw d) :
    (driven stages).select d args = some pair ∧
    (readInputs args).run d = .ok PC.inputs ∧
    selectPair o1 PC.inputs = some report ∧
    DriverOpenSelect.decode ["a.o","b.o"] pair.files = .ok [PC.a,SystemExample.b] ∧
    (∀ strip, (DriverStripParity.job strip ["a.o","b.o"] >>= System.program).run d = .ok PC.program) ∧
    ClaimAt selectPair o1 PC.inputs ∧
    Chosen.Settled o1 PC.inputs (System.named PC.inputs PC.fate.link) PC.program ∧
    ¬ Excused PC.program ∧ report.uses PC.program = [(0,pc32)] ∧
    PC.program.link.place (PC.program.link.key 0 pc32.symbol) = .inside 1 1 0 ∧
    report.homes["f"]? = some (.inside ("b.o",0) 1 0) := by
  obtain ⟨run,os,c⟩ := DriverOpenSelect.batch raw.batch
  have same : os = [PC.a,SystemExample.b] :=
    (List.map_inj_right (f := Input.object) fun _ _ => Input.object.inj).mp
      (Except.ok.inj (c.opened.symm.trans raw.batch.opened))
  subst os
  refine ⟨run,raw.batch.run,selectedPair,c.decoded,fun strip => (pairRun raw strip).2.2.1,
    obligations,(pairRun raw true).2.2.2,PC.unexcused,?_,
    PC.crossFile.2.1,DriverHomePair.home.2.1⟩
  rw [DriverHomePair.uses,DriverHomePair.live,ite_eq_left rfl]

/-- No allowed extension can rescue the same report with f moved to a.o. -/
theorem wrongProvider :
    Raw PC.files ∧
    ¬ ∃ extra, PC.program.allows extra = true ∧
      {report with homes := report.homes.insert "f" (.inside ("a.o",0) 1 0)}.Fits
        (PC.program.grown extra) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_⟩
  rintro ⟨extra,allowed,fits⟩
  rw [(DriverNoGrowPair.selection.unique report extra).mp allowed,
    DriverNoGrowPair.selection.unchanged report DriverNoGrowPair.plain] at fits
  let bad := {report with homes := report.homes.insert "f" (.inside ("a.o",0) 1 0)}
  have none_ : (bad.moved PC.program).isEmpty = true :=
    fits _ (List.getElem_mem (l := bad.conditions PC.program) (n := 2) (by simp [Chosen.conditions]))
  have wrong : target ∈ bad.moved PC.program := DriverHomePair.wrongFile
  rw [List.isEmpty_iff.mp none_] at wrong
  cases wrong

#print axioms claim_iff
#print axioms renumber
#print axioms claimAt_iff
#print axioms selectedPair
#print axioms settled
#print axioms pairSettled
#print axioms obligations
#print axioms pairClaim
#print axioms wrongProvider
end LinkReference.Equivalence.DriverDirectChoose
