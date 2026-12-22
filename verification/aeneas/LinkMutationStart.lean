import Control_bald_output_patch
import LinkMutationCalls

/-! Validate both ways into the window code with no build ID, including
the branch with no operations and both outcomes of staging. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control Control_bald_output_patch

def commit : Code := ⟨fn_commit,data_fn_commit⟩

def input : State V := {env :=
  [("_1",.image),("_2",.par),("_3",.tx),("_4",.mode),("_5",.cache)]}

def parts : Env V :=
  [("_6",.path),("_7",.file),("_8",.map),("_9",.arch),("_10",.ranges),("_12",.lld),
   ("_13",.operations),("_14",.buildId),("_5",.cache),("_2",.par),("_3",.tx),("_4",.mode)]

def start (c : Code) : Option Unit := do
  let initial ← machine.path c input 0 3 (branch "_17" 4 10)
  initial.check (("_17",.empty) :: parts)
  let empty ← machine.path c initial 4 5 (branch "_19" 6 9)
  empty.check [("_19",.noId)]
  let skip ← machine.path c empty 6 8 (.jump 245)
  let done ← machine.path c skip 245 251 .ret
  done.check [("_0",.clean)]
  let work ← machine.path c initial 10 11 (present "_5" 12 14)
  work.check parts

def stage (c : Code) : Option Unit := do
  let released ← machine.path c {env := parts} 12 13 (.jump 14)
  released.check parts [.release]
  let staged ← machine.path c {env := parts} 14 16 (checked "_26" 17 241)
  staged.check (("_26",.staged) :: parts) [.stage]
  let stopped ← machine.path c staged 241 251 .ret
  stopped.check [("_0",.failStage)] [.stage]

def registers : Env V :=
  [("_6",.path),("_7",.file),("_8",.map),("_13",.operations),("_14",.buildId),
   ("_46",.fillFn),("_50",.handled),("_60",.dirty),("_69",.iter)]

def submit (c : Code) : Option Unit := do
  let init : State V := {env := ("_26",.staged) :: parts}
  let loop ← machine.path c init 17 28 (.jump 29)
  loop.check registers [.populate,.handled,.dirty,.iter]

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem starts : start commit = some () := by decide +kernel
theorem stages : stage commit = some () := by decide +kernel
theorem submits : submit commit = some () := by decide +kernel

end LinkPatch.Mutation.Commit
