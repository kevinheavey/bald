import DriverProductionMissingStage

/-! Check the production interfaces on the existing renamed PC32 pair.
Use the completed gather directly so this check is independent of
the opaque archive exclusion in AsksSystemFor. -/
namespace LinkReference.Equivalence.DriverProductionMissing
open SystemLink DriverGnuDomain DriverGnuDomain.MissingPair
open DriverGnuDomain.MissingPair.Direct (calls selects selected rowsOf tracked)
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

private theorem pairSources : DriverDomainNames.Sources MissingPair.program.link.source := by
  intro f n place _ _
  have lt := place.1
  rw [show MissingPair.program.link.source.files.size = 2 by kernel_rfl] at lt
  have split : f = 0 ∨ f = 1 := by omega
  rcases split with rfl | rfl
  · exact ⟨_,_,_,regularFirst,read_a,by kernel_rfl⟩
  · exact ⟨_,_,_,callee,SystemExample.read_b,by kernel_rfl⟩

private theorem pairMasks : Masks calls (Direct.selected a) MissingPair.program report := by
  have all : (Live.places MissingPair.program.link.source).all (fun (f,n) =>
      !MissingPair.program.link.source.dropped[f]!.contains n &&
        (!(Live.at' MissingPair.program.link.source f n).alloc ||
          report.keeps MissingPair.program (f,n))) = true := by cbv
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro d _ f n place
    exact (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all (f,n) ((Live.mem_places _).mpr place))).1.symm
  · intro f n place alloc
    have h := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all (f,n) ((Live.mem_places _).mpr place))).2
    simpa [alloc,Direct.selected] using h

/-- No RootUse, pass law, scan or response supplied. Both the
policy-aware check and the original model reject this live site. -/
theorem pair :
    let x := Direct.selected a
    let next := withDiagnostic calls (check rowsOf (·.files))
    Original MissingPair.program code ∧
    next.undefined x.settings x.files x.binding x.live = none ∧
    (driven next).link files args = none ∧
    calls.undefined x.settings x.files x.binding x.live = none := by
  have mem : code ∈ MissingPair.program.atoms := by
    rw [← Array.mem_toList_iff,show MissingPair.program.atoms.toList = pieces from pieces_is]
    exact List.mem_cons_self
  have rel : use ∈ code.data.relocs := by rw [site.2.2.2.1]; simp
  have orig : Original MissingPair.program code :=
    gathered (trim_exact trims).1 ordinary.2.1 pairSources _ (List.mem_toArray.mp mem)
  have early : Early MissingPair.program
      (MissingPair.program.link.key code.file use.symbol) := by
    right
    rw [site.2.2.2.2.2.2.2.1]
    decide
  have ok := refusal (rows := rowsOf) (objects := (·.files)) (u := a)
    orig mem rel lacks early selects pairMasks fits tracked
    (by rw [site.1]; rfl) (by rw [site.1]; kernel_rfl)
  refine ⟨orig,ok.1,ok.2,?_⟩
  change (if ((rowsOf (Direct.selected a)).errors (Direct.liveOf (Direct.selected a))).isEmpty
    then some () else none) = none
  rw [Direct.controls.1]
  rfl

#print axioms pair
end LinkReference.Equivalence.DriverProductionMissing
