import DriverDuplicateRegularInputs
import DriverAuditRefusalObject

/-! Both snapshots are in the raw GNU domain. Replay the same job on the weak input. -/
namespace LinkReference.Equivalence.DriverAuditRefusal.Weak
open LinkReference CoreLink LinkEvaluate
open DriverDuplicateRegular (args inv j1 stateOf job_ plugged given src o1 flag edit_b)
open SystemExample (b)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def disk (bytes : ByteArray) : Files where
  read p := if p = "a.o" then some bytes else if p = "b.o" then some second else none

abbrev files := disk first

theorem pair {bytes : ByteArray} (h : DriverGnuDomain.regular bytes = true) :
    DriverGnuDomain.Domain (disk bytes) args := by
  refine ⟨false,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,bytes,rfl,h⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,second,by simp [disk],small_b⟩

theorem member : DriverGnuDomain.Domain files args := pair small_a
theorem original : DriverGnuDomain.Domain DriverDuplicateRegular.files args :=
  pair (bytes := DriverDuplicateRegular.first) (by decide +kernel)

theorem hands : HandsFor inv files args j1 := by
  rw [← job_]
  exact .intro (words := args) (s := stateOf) (by kernel_rfl) plugged
    (by kernel_rfl) given (by kernel_rfl) ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
    (.inr (by rw [job_]; kernel_rfl))

noncomputable def inputs : List SystemLink.Input := [.object a,.object b]
theorem edit_a : SystemLink.Finish.edit j1.finish o1 "a.o" false first = .ok a := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "a.o" first) = _
  rw [read_a]; kernel_rfl
theorem opened : go (System.opened j1) files = .ok (src,o1,inputs) := by
  have sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
  have target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
  have setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by
    rw [go_is]; kernel_rfl
  have reads : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
    have da : (Disk.read "a.o" : Snapshot _).run files = .ok first := by kernel_rfl
    have db : (Disk.read "b.o" : Snapshot _).run files = .ok second := by kernel_rfl
    have oa := DriverGnuDomain.dispatch ⟨j1.finish,o1⟩ (flag 0) da small_a
    have ob := DriverGnuDomain.dispatch ⟨j1.finish,o1⟩ (flag 1) db small_b
    rw [edit_a,← go_is] at oa
    rw [edit_b,← go_is] at ob
    rw [DriverDuplicateRegular.named]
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

#print axioms original
#print axioms member
#print axioms hands
#print axioms opened
end LinkReference.Equivalence.DriverAuditRefusal.Weak
