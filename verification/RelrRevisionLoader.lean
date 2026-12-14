import RelrComparison

/-!
Evaluating a curried update as a function of its destination byte can
repeat implicit-addend reads for every byte of every later read. Record
each computed value once. The refinement does not require disjoint
operations, so even overlapping reads see exactly the preceding writes.
-/
namespace Relr.Elf

open Store Mixed

def stage (w bias : Nat) (f : File) : List Write → List Action → List Write
  | ws, [] => ws
  | ws, a::rest =>
    let old := a.explicitValue.getD (peek w (queue f ws) a.site)
    let data := order false (octets w ((old + bias) % History.modulus w))
    stage w bias f (ws ++ [⟨a.site,data⟩]) rest

theorem stage_exact (w bias : Nat) (f : File) (ws : List Write) (ops : List Action) :
    queue f (stage w bias f ws ops) = ops.foldl (update w bias) (queue f ws) := by
  induction ops generalizing ws with
  | nil => rfl
  | cons a rest ih =>
    rw [stage, ih, queue_append]
    rfl

def replay (b : ByteArray) (e : Parsed) (anchor bias : Nat) (ops : List Action)
    (positions : List Nat) : List Observation :=
  let f := mapped b e
  let ws := stage e.width bias f [] ops
  positions.map fun site =>
    let n := visits ops site
    let v := peek e.width (queue f ws) site
    (n, if n = 0 then v else
      (v + History.modulus e.width - (anchor + bias) % History.modulus e.width) % History.modulus e.width)

theorem replay_exact : replay = observe := by
  funext b e anchor bias ops positions
  simp only [replay,stage_exact,queue_nil,observe,loaded]

end Relr.Elf
