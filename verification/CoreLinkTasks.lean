import CoreLink

/-! Independent work on all processors. A task is the value of its function, so nothing but the
time depends on it. -/
namespace CoreLink

/-- Compute `f` for each element. The first error counts. -/
def separately (f : α → Result β) (xs : List α) : Result (List β) := xs.mapM f

def separatelyTasks (f : α → Result β) (xs : List α) : Result (List β) :=
  match xs with
  | [] | [_] => xs.mapM f
  | xs => (xs.map fun x => Task.spawn fun _ => f x).mapM Task.get

@[csimp] theorem separately_tasks : @separately = @separatelyTasks := by
  funext α β f xs
  have : (xs.map fun x => Task.spawn fun _ => f x).mapM Task.get = xs.mapM f := by
    rw [List.mapM_map]; rfl
  unfold separately separatelyTasks
  split <;> first | rfl | exact this.symm

/-- The elements in groups of `n`. -/
def chunks (n : Nat) (xs : Array α) : List (Array α) :=
  (List.range ((xs.size+n-1)/n)).map fun i => xs.extract (i*n) (i*n+n)

end CoreLink
