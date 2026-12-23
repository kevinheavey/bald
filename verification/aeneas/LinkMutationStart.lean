import Control_bald_output_patch
import LinkMutationCalls

/-! Validate both ways into the window code with no build ID, including
the branch with no operations and both outcomes of staging. Nothing is
written unless the staged file is still the image that was proved. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control Control_bald_output_patch

def commit : Code := ⟨fn_commit,data_fn_commit⟩

def input : State V := {env :=
  [("_1",.image),("_2",.par),("_3",.tx),("_4",.mode),("_5",.cache),("_6",.proved)]}

def parts : Env V :=
  [("_7",.path),("_8",.file),("_9",.map),("_10",.arch),("_11",.ranges),("_13",.lld),
   ("_14",.operations),("_15",.buildId),("_5",.cache),("_2",.par),("_3",.tx),("_4",.mode),("_6",.proved)]

def start (c : Code) : Option Unit := do
  let initial ← machine.path c input 0 3 (branch "_18" 4 10)
  initial.check (("_18",.empty) :: parts)
  let empty ← machine.path c initial 4 5 (branch "_20" 6 9)
  empty.check [("_20",.noId)]
  let skip ← machine.path c empty 6 8 (.jump 260)
  let done ← machine.path c skip 260 266 .ret
  done.check [("_0",.clean)]
  let work ← machine.path c initial 10 11 (present "_5" 12 14)
  work.check parts

def stage (c : Code) : Option Unit := do
  let released ← machine.path c {env := parts} 12 13 (.jump 14)
  released.check parts [.release]
  let staged ← machine.path c {env := parts} 14 16 (checked "_27" 17 256)
  staged.check (("_27",.staged) :: parts) [.stage]
  let stopped ← machine.path c staged 256 266 .ret
  stopped.check [("_0",.failStage)] [.stage]

def registers : Env V :=
  [("_7",.path),("_8",.file),("_9",.map),("_14",.operations),("_15",.buildId),
   ("_68",.fillFn),("_72",.handled),("_82",.dirty),("_91",.iter)]

def submit (c : Code) : Option Unit := do
  let init : State V := {env := ("_27",.staged) :: parts}
  let asked ← machine.path c init 17 20 (branch "_37" 21 33)
  asked.check (("_37",.changed) :: parts) [.proven]
  let refused ← machine.path c asked 21 28 (.jump 260)
  let stopped ← machine.path c refused 260 266 .ret
  stopped.check [("_0",.refused)] [.proven]
  let loop ← machine.path c asked 33 43 (.jump 44)
  loop.check registers [.proven,.populate,.handled,.dirty,.iter]

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem starts : start commit = some () := by decide +kernel
theorem stages : stage commit = some () := by decide +kernel
theorem submits : submit commit = some () := by decide +kernel

end LinkPatch.Mutation.Commit
