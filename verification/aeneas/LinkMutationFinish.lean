import LinkMutationGaps

/-! A timestamp error after closing the mapping is still a patch
failure. It cannot return the completed dirty list. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control

def finish (c : Code) : Option Unit := do
  let s ← machine.path c {env := terminal} 87 94 (checked "_364" 95 104)
  s.check [("_364",.stamped),("_82",.dirty)] [.closed,.timestamp]
  let good ← machine.path c s 95 103 (.jump 266)
  let ok ← machine.path c good 266 266 .ret
  ok.check [("_0",.success)] [.closed,.timestamp]
  let bad ← machine.path c s 104 107 (.jump 157)
  let next ← machine.path c bad 157 158 (.jump 260)
  let err ← machine.path c next 260 266 .ret
  err.check [("_0",.failStamp)] [.closed,.timestamp]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem finishes : finish commit = some () := by decide +kernel

def ready (c f : Code) : Option Unit := do
  start c
  stage c
  submit c
  choose c
  parallel c
  sequential c
  gaps c
  stream c
  exhausted c
  equalSlot f
  rewrites c
  finish c

theorem decoded : ready commit fill = some () := by
  simp only [ready,starts,stages,submits,chooses,skips,copies,enters,streams,exhausts,
    noFill,preserves,finishes]
  rfl

end LinkPatch.Mutation.Commit
#print axioms LinkPatch.Mutation.Commit.decoded
