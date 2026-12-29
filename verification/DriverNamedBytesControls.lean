import DriverNamedBytesSchedule

/-! Without separation, issuing notes immediately after inputs can
change the result. The six-stage order is still realizable. -/
namespace DriverNamedBytes.Controls
open LinkRoutes DriverAppliedJobs

private def one : Content := ⟨[(0,1)],[(0,4)]⟩
private def jobs : List Stores := [one.inputs ++ one.notes,[(0,2)],[(0,3)],[],[]]

theorem overlap :
    (∃ ts es, applyJobs jobs (zeros 1) ts = some (es,⟨#[4]⟩)) ∧
    (∃ ts es, applyJobs jobs (zeros 1) ts = some (es,⟨#[3]⟩)) ∧
    applyJobs jobs (zeros 1) ([0,1,2,0,0,1,2,3].map some) = none := by
  refine ⟨realize one [(0,2)] [(0,3)] [] [] (zeros 1),?_,rfl⟩
  exact ⟨[0,0,0,1,1,2,2,3,4].map some,_,rfl⟩

#print axioms overlap
end DriverNamedBytes.Controls
