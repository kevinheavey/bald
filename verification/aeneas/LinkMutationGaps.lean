import LinkMutationIteration

/-! Track a selective copy from the current validated operation to
the corresponding subrange of the mapped file. Each iteration
records that exact interval before advancing. Exhaustion invokes
refill and appends the two enclosing ranges. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control

def copying : Env V := ("_152",.gaps)::("_156",.cursor)::registers

def gaps (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 44 45 (casesOf "_92" 46 145)
  let t ← machine.path c s 145 145 dispatch
  let u ← machine.path c t 191 193 (.jump 194)
  u.check copying [.next,.cursor]
  let v ← machine.path c {env := copying} 194 195 (casesOf "_157" 196 208)
  v.check (("_157",.item)::copying) [.item]

def stream (c : Code) : Option Unit := do
  let state : State V := {env := ("_157",.item)::copying}
  let s ← machine.path c state 208 217 (.jump 194)
  s.check copying [.streamed,.noted]

def exhausted (c : Code) : Option Unit := do
  let state : State V := {env := ("_157",.item)::copying}
  let s ← machine.path c state 196 207 (.jump 247)
  let t ← machine.path c s 247 247 (.jump 44)
  t.check registers [.refill,.extend]

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem enters : gaps commit = some () := by decide +kernel
theorem streams : stream commit = some () := by decide +kernel
theorem exhausts : exhausted commit = some () := by decide +kernel

end LinkPatch.Mutation.Commit
