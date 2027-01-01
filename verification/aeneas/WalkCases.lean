import GcEdges

/-! A graph of six sections, where 0 leads to 1, 1 and 2 to each other, and 4 to 5. Sections from 10 on cannot be read. -/
open Aeneas Aeneas.Std Result
open bald_gc_edges.walk
namespace WalkCases

private def stack : Stack (List Nat) Nat where
  coredefaultDefaultInst := { default := ok [] }
  push := fun s n => ok (n :: s)
  pop := fun s => ok (s.head?,s.tail)

private def mark : core.ops.function.FnMut (List Nat) Nat Bool where
  FnOnceInst := { call_once := fun _ _ => ok true }
  call_mut := fun m n => ok (!m.contains n,if m.contains n then m else m ++ [n])

private def targets : Nat → List Nat
  | 0 => [1]
  | 1 => [2]
  | 2 => [1]
  | 3 => [10]
  | 4 => [5]
  | _ => []

private def edges : Edges Unit Nat (Work (List Nat) (List Nat)) Unit where
  follow := fun e n w => do
    let w' ← (targets n).foldlM (fun w t => Work.reach ⟨⟨fun x => ok x,fun _ y => ok y⟩⟩ stack mark w t) w
    ok (if n < 10 then .Ok () else .Err (),e,w')

/-- Whether the walk from one section could read all it reached, and what it marked. -/
def walk (root : Nat) : Option (Bool × List Nat) :=
  match (expand stack edges ⟨[root],[root]⟩ ()).match with
  | .ok (r,w,_) => some (r.ok?,w.mark)
  | _ => none

def WalkMarks := walk 0
def WalkFails := walk 3

end WalkCases
