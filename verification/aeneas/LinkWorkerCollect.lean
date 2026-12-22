import LinkWorkerCallback

/-! Slice values to the global count before constructing the paired
workers. The initial value of every covered cell may be significant
to the callback. Short storage fails before any callback runs. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Worker
set_option maxHeartbeats 3000000

variable {G V R : Type} {swept : List Std.U64} {f : Callback G V R}
    {gs : List G} {vs : List V} {after : Columns G V R} {schedule : List Iteration}

def start (gs : List G) (vs : List V) : Columns G V R :=
  ⟨gs,vs.take gs.length,List.replicate gs.length none⟩

def collect (requested : Std.Usize) (swept : List Std.U64) (f : Callback G V R)
    (gs : List G) (vs : List V) (schedule : List Iteration) : Result (Columns G V R) := do
  let c ← configure requested
  if gs.length ≤ vs.length then run (visit c swept f) schedule (start gs vs)
  else fail .panic

theorem short (requested : Std.Usize) (swept : List Std.U64) (f : Callback G V R)
    (missing : vs.length < gs.length) (schedule : List Iteration) :
    collect requested swept f gs vs schedule = fail .panic := by
  rw [collect,(configured requested).1,bind_ok,ite_eq_right (Nat.not_le.mpr missing)]

theorem collect_all {requested : Std.Usize}
    (serial : Serial (config requested) swept f (start gs vs) after)
    (room : gs.length ≤ vs.length)
    (order : schedule.Perm (tasks (config requested).width gs.length)) :
    collect requested swept f gs vs schedule = ok after := by
  rw [collect,(configured requested).1,bind_ok,ite_eq_left room]
  exact serial.collected (configured requested).2.1 order

theorem paired (w : Nat) (gs : List G) (vs : List V) (room : gs.length ≤ vs.length) (k : Nat) :
    (block w k (vs.take gs.length)).length = (block w k gs).length ∧
    positions w gs.length k = (List.range (block w k gs).length).map (Iteration.mk k) := by
  simp only [block,List.length_take,List.length_drop,Nat.min_eq_left room,positions,and_self]

theorem locations {requested : Std.Usize} {x : Iteration} (fit : gs.length ≤ Std.Usize.max)
    (room : gs.length ≤ vs.length)
    (mem : x ∈ tasks (config requested).width gs.length) :
    let w := (config requested).width
    x.offset < (block w x.chunk gs).length ∧
    x.offset < (block w x.chunk (vs.take gs.length)).length ∧
    boundary w gs.length x.chunk = base w x.chunk ∧
    base w x.chunk ≤ x.id w ∧ x.id w < gs.length ∧ x.id w ≤ Std.Usize.max := by
  have pos := (configured requested).2.1
  obtain ⟨hit,_,inside⟩ := task mem
  refine ⟨lane mem,lane ?_,(span pos fit hit).1,Nat.le_add_right ..,inside,inside.le.trans fit⟩
  rwa [List.length_take,Nat.min_eq_left room]

end LinkReference.Worker
