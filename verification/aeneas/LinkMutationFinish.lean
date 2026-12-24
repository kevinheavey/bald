import LinkMutationGaps

/-! A timestamp error after closing the mapping is still a patch
failure. It cannot return the completed dirty list. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control

def finish (c : Code) : Option Unit := do
  let s ← machine.path c {env := terminal} 88 95 (checked "_222" 96 105)
  s.check [("_222",.stamped),("_85",.dirty)] [.closed,.timestamp]
  let good ← machine.path c s 96 104 (.jump 188)
  let ok ← machine.path c good 188 188 .ret
  ok.check [("_0",.success)] [.closed,.timestamp]
  let bad ← machine.path c s 105 108 (.jump 158)
  let next ← machine.path c bad 158 159 (.jump 182)
  let err ← machine.path c next 182 188 .ret
  err.check [("_0",.failStamp)] [.closed,.timestamp]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem finishes : finish commit = some () := by decide +kernel

/-- The programs of the commit, in the order in which they call each other. -/
structure Programs where
  commit : Code
  writer : Code
  fill : Code
  recorder : Code
  interval : Code

def programs : Programs := ⟨commit,writer,fill,recorder,interval⟩

def ready (p : Programs) : Option Unit := do
  start p.commit
  stage p.commit
  submit p.commit
  choose p.commit
  parallel p.commit
  sequential p.commit
  copyWindow p.writer
  gaps p.writer
  stream p.writer
  exhausted p.writer
  equalSlot p.fill
  recordWindow p.recorder
  recordGaps p.recorder
  target p.interval
  rewrites p.commit
  finish p.commit

theorem decoded : ready programs = some () := by
  simp only [ready,programs,starts,stages,submits,chooses,skips,writes,copies,enters,streams,
    exhausts,noFill,records,lists,targets,preserves,finishes]
  rfl

end LinkPatch.Mutation.Commit
#print axioms LinkPatch.Mutation.Commit.decoded
