import LinkMutationIteration

/-! Track a selective copy from the current validated operation to
the corresponding subrange of the mapped file. Each iteration copies one
of its intervals, and exhaustion invokes refill. The record of the
operation has the same intervals, in the same order, and then the two
enclosing ranges. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control Control_bald_output_patch

def interval : Code := ⟨fn_target,data_fn_target⟩

def copying : Env V := ("_23",.gaps)::("_27",.cursor)::writing

def gaps (c : Code) : Option Unit := do
  let s ← machine.path c {env := writing} 0 0 (kinds "(*_2)" 1 2 12 29 31)
  let t ← machine.path c s 12 14 (.jump 15)
  t.check copying [.cursor]
  let u ← machine.path c {env := copying} 15 16 (casesOf "_28" 17 23)
  u.check (("_28",.item)::copying) [.item]

def stream (c : Code) : Option Unit := do
  let state : State V := {env := ("_28",.item)::copying}
  let s ← machine.path c state 23 28 (.jump 15)
  s.check copying [.streamed]

def exhausted (c : Code) : Option Unit := do
  let state : State V := {env := ("_28",.item)::copying}
  let s ← machine.path c state 17 22 (.jump 47)
  let t ← machine.path c s 47 47 .ret
  t.check [("_0",.skip)] [.refill]

def recordGaps (c : Code) : Option Unit := do
  let s ← machine.path c {env := recording} 0 0 (kinds "(*_2)" 1 2 8 18 22)
  let t ← machine.path c s 8 17 (.jump 32)
  let u ← machine.path c t 32 32 .ret
  u.check [("_0",.skip)] [.cursor,.noted,.extend]

/-- The interval that note_written lists for one copy. -/
def target (c : Code) : Option Unit := do
  let s ← machine.path c {env := [("_2",.copyArgs)]} 0 2 .ret
  s.check [("_0",.bounds)]

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem enters : gaps writer = some () := by decide +kernel
theorem streams : stream writer = some () := by decide +kernel
theorem exhausts : exhausted writer = some () := by decide +kernel
theorem lists : recordGaps recorder = some () := by decide +kernel
theorem targets : target interval = some () := by decide +kernel

end LinkPatch.Mutation.Commit
