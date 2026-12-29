import DriverRouteEvidenceCommand
import DriverGnuDomainExamples

/-! Keep argv fixed and put the same definition of f at both paths.
Only exhibit the clash required by the claim. -/
namespace LinkReference.Equivalence.DriverGnuDomain.Clash
open LinkReference CoreLink LinkEvaluate
open DriverRouteEvidence.Witness (args stateOf job_ plugged given j1 src o1 flag edit_b)
open SystemExample (b read_b)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def files : Files where
  read p := if p = "a.o" then some second else if p = "b.o" then some second else none

theorem member : Domain files args := pair callee

theorem hands : HandsFor inv files args j1 := by
  rw [← job_]
  exact .intro (words := args) (by rw [expansion member]; rfl) plugged
    (s := stateOf) (by rw [interpret member]; kernel_rfl) given (by kernel_rfl)
    ((gnuMatches member _).mpr (by kernel_rfl)) (.inr (by rw [job_]; kernel_rfl))

noncomputable def a : SystemLink.ObjectFile := {b with path := "a.o"}
noncomputable def inputs : List SystemLink.Input := [.object a,.object b]

theorem read_a : SystemLink.ObjectFile.read "a.o" second = .ok a := by
  have h := read_b
  unfold SystemLink.ObjectFile.read CoreLink.label at h ⊢
  cases e : SystemLink.ObjectFile.decode second with
  | error msg => rw [e] at h; cases h
  | ok f =>
    rw [e] at h
    change Except.ok _ = Except.ok b at h
    unfold a
    rw [← Except.ok.inj h]
    rfl

theorem edit_a : SystemLink.Finish.edit j1.finish o1 "a.o" false second = .ok a := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "a.o" second) = _
  rw [read_a]; kernel_rfl

theorem opened : go (System.opened j1) files = .ok (src,o1,inputs) := by
  have sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
  have target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
  have setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by
    rw [go_is]; kernel_rfl
  have reads : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
    have da : (Disk.read "a.o" : Snapshot _).run files = .ok second := by kernel_rfl
    have db : (Disk.read "b.o" : Snapshot _).run files = .ok second := by kernel_rfl
    have oa := dispatch ⟨j1.finish,o1⟩ (flag 0) da callee
    have ob := dispatch ⟨j1.finish,o1⟩ (flag 1) db callee
    rw [edit_a,← go_is] at oa
    rw [edit_b,← go_is] at ob
    rw [DriverRouteEvidence.Witness.named]
    unfold System.openInputs System.openInputs System.openInputs
    simp only [go_bind,oa,ob,Except.map,ok_bind,go_pure]
    rfl
  have gather : go (System.gathered j1 src o1) files = .ok inputs := by
    unfold System.gathered
    rw [show (o1.lazy && !j1.finish.wrap.isEmpty) = false from by kernel_rfl, ite_eq_right (by decide)]
    simp only [go_bind,reads,ok_bind]
    rw [go_is]; kernel_rfl
  unfold System.opened
  simp only [go_bind,sources,ok_bind,target,setting,gather]
  simp only [go_is]
  kernel_rfl

evaluated chosen : CoreLink.Result SystemLink.Choosing :=
  SystemLink.Request.choose {SystemLink.request o1 with multiple := true} (SystemLink.supplied o1 inputs)
evaluated choice : SystemLink.Choosing := chosen.toOption.getD {}
evaluated selected : List SystemLink.ObjectFile := choice.files.toList
evaluated dropped : List (Std.HashSet Nat) := choice.dropped.toList
evaluated offers : List (Offer SystemLink.Claim) := (b.summary {}).offers.toList

theorem clashes : ClashesFor inv files args := by
  have both : SystemLink.Request.choose {SystemLink.request o1 with multiple := true}
      (SystemLink.supplied o1 inputs) = .ok choice := by rw [chosen_is,← choice_is]; rfl
  have offer : (⟨"f",1,.regular false⟩ : Offer SystemLink.Claim) ∈ (b.summary {}).offers := by
    rw [← Array.mem_toList_iff,offers_is]
    exact List.mem_cons_self
  refine .twice hands ((go_is _ _).symm.trans opened) (by rw [DriverRouteEvidence.Witness.agreed_is]; rfl)
    (by kernel_rfl) (by kernel_rfl) both
    (SystemLink.Choosing.Twice.clash ⟨"f",0,1,1,1,a,b,{},{},.inl (by decide),?_,?_,?_,?_,offer,offer⟩)
  · rw [← Array.getElem?_toList,selected_is]; rfl
  · rw [← Array.getElem?_toList,dropped_is]; rfl
  · rw [← Array.getElem?_toList,selected_is]; rfl
  · rw [← Array.getElem?_toList,dropped_is]; rfl

theorem witness : ∃ f xs, Domain f xs ∧ ClashesFor inv f xs := ⟨_,_,member,clashes⟩

#print axioms witness
end LinkReference.Equivalence.DriverGnuDomain.Clash
