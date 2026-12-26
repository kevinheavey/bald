import DriverFreshZeros

namespace DriverFreshZeros.Examples
open LinkRoutes

/-- Inputs overwrite their own byte, unwind and notes follow, and the
last header byte lands exactly at the end of the requested prefix. -/
def jobs : List Stores :=
  [[(1,9),(1,10)],[],[(5,20)],[(6,30)],[(8,40)],[(9,50)]]

theorem mappedOnce : mapped 12 10 [0,0,11] = some (zeros 10) :=
  mapped_eq (by decide) (by simp)

theorem valid : Replay 10 jobs (zeros 10) (jobs.foldl write (zeros 10)) := by
  apply replay mappedOnce
  · simp [Bounded,jobs] <;> grind
  · simp [Apart,jobs] <;> grind

theorem interior :
    (jobs.foldl write (zeros 10)).extract 2 5 = zeros 3 :=
  valid.holes 2 3 (by decide) (by simp [Gap,jobs] <;> grind)

example : (jobs.foldl write (zeros 10)).data = #[0,10,0,0,0,20,30,0,40,50] := by decide

example : (write (zeros 10) [(1,9),(1,10)]).data[5]? = some 0 :=
  valid.ready [[(1,9),(1,10)],[]] [[(5,20)],[(6,30)],[(8,40)],[(9,50)]] rfl
    [(5,20)] (by simp) (5,20) (by simp)

example : mapped 10 10 [] = some (zeros 10) := mapped_eq (by decide) (by simp)
example : mapped 9 10 [] = none := by decide
example : mapped 12 10 [12] = none := by decide
example : ¬ Bounded 10 [[(10,1)]] := by simp [Bounded]
example : ¬ Apart [[(1,9)],[(1,0)]] := by simp [Apart]
example : ¬ Gap jobs 2 4 := by simp [Gap,jobs]
example : (resize ⟨#[7]⟩ 3).data = #[7,0,0] := by decide

#print axioms interior
end DriverFreshZeros.Examples
