import DriverThreadsReplay

namespace DriverThreads.Examples
open LinkRoutes

private def queues : List Stores :=
  [[(0,1), (0,2), (1,3)], [], [(2,4), (0,5)]]

/-- Yield in the middle of both writers, then drain. Empty, unknown and
zero-length requests leave writer indices and the next store unchanged. -/
private def plan : Plan := [(0,1), (1,3), (9,2), (2,0), (2,1), (2,8)]

example : trace plan queues = [(0,1), (2,4), (0,5), (0,2), (1,3)] := by decide
example : (chunks plan 4 queues).data = #[2,3,4,0] := by decide
example : (serial 4 queues).data = #[5,3,4,0] := by decide
example : chunks plan 4 queues ≠ serial 4 queues := by
  intro eq
  have different : (chunks plan 4 queues).data ≠ (serial 4 queues).data := by decide
  exact different (congrArg ByteArray.data eq)

example : (chunks plan 0 queues).data = #[] := by decide
example : (chunks plan 2 queues).data = #[2,3] := by decide
example : (chunks plan 2 []).data = #[0,0] := by decide

/-- Even with repeated stores by one writer, separation suffices. -/
example (p : Plan) (n : Nat) :
    chunks p n [[(0,1), (0,2)], [(1,3)]] = serial n [[(0,1), (0,2)], [(1,3)]] :=
  agrees p n (by simp [Apart]; grind)

/-- Reversing two stores within a single queue is impossible. -/
example : ¬ Mixed [[(0,1), (0,2)]] [(0,2), (0,1)] := by
  intro h
  cases h with
  | cons tail step =>
    cases tail
    cases step

end DriverThreads.Examples
