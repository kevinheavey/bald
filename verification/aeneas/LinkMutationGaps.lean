import LinkMutationIteration

/-! Track a selective copy from the current validated operation to
the corresponding subrange of the mapped file. Each iteration
records that exact interval before advancing. Exhaustion invokes
refill and appends the two enclosing ranges. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control

def copying : Env V := ("_130",.gaps)::("_134",.cursor)::registers

def gaps (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 29 30 (casesOf "_70" 31 130)
  let t ← machine.path c s 130 130 dispatch
  let u ← machine.path c t 176 178 (.jump 179)
  u.check copying [.next,.cursor]
  let v ← machine.path c {env := copying} 179 180 (casesOf "_135" 181 193)
  v.check (("_135",.item)::copying) [.item]

def stream (c : Code) : Option Unit := do
  let state : State V := {env := ("_135",.item)::copying}
  let s ← machine.path c state 193 202 (.jump 179)
  s.check copying [.streamed,.noted]

def exhausted (c : Code) : Option Unit := do
  let state : State V := {env := ("_135",.item)::copying}
  let s ← machine.path c state 181 192 (.jump 232)
  let t ← machine.path c s 232 232 (.jump 29)
  t.check registers [.refill,.extend]

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem enters : gaps commit = some () := by decide +kernel
theorem streams : stream commit = some () := by decide +kernel
theorem exhausts : exhausted commit = some () := by decide +kernel

end LinkPatch.Mutation.Commit
