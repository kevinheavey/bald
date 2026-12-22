import Lean
import Aeneas.Control

/-! Access a large control graph one chunk at a time. Normalizing the
entire nested array append for one basic block can exhaust the kernel.
The equality with the original program is checked by reflexivity at
each use. Nothing depends on chunk names, widths or a custom evaluator. -/
namespace Observe
open Aeneas.Control

abbrev Chunks := List Program

def flatten : Chunks → Program
  | [] => #[]
  | p :: ps => ps.foldl (· ++ ·) p

def read : Chunks → Nat → Option (Option Block)
  | [], _ => none
  | p :: ps, n => if n < p.size then p[n]? else read ps (n - p.size)

private theorem split (p : Program) (ps : Chunks) :
    flatten (p :: ps) = p ++ flatten ps := by
  induction ps generalizing p with
  | nil => simp [flatten]
  | cons q ps ih =>
    change flatten ((p ++ q) :: ps) = _
    rw [ih,ih q,Array.append_assoc]

theorem size_flatten (ps : Chunks) : (flatten ps).size = (ps.map Array.size).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [split,ih]

theorem at_block (ps : Chunks) (n : Nat) : read ps n = (flatten ps)[n]? := by
  induction ps generalizing n with
  | nil => simp [read,flatten]
  | cons p ps ih =>
    rw [read,split,Array.getElem?_append]
    split <;> simp [ih]

open Lean Elab Term in
/-- Reuse the generated array operands as terms. Fail on a shape
that cannot be projected, including an unexpected append operand. -/
elab "chunks% " n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let .defnInfo d ← getConstInfo name | throwError "expected a control program"
  let mut block := d.value
  let mut tail := []
  for _ in [:d.value.approxDepth.toNat] do
    if !block.isAppOf ``HAppend.hAppend then break
    let some rhs := block.getAppArgs.back? | throwError "missing chunk"
    tail := rhs :: tail
    block := block.appFn!.appArg!
  if !block.isConst || !tail.all (·.isConst) then throwError "expected generated chunks"
  Lean.Meta.mkListLit (mkConst ``Program) (block :: tail)

end Observe
