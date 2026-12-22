import Control_bald_output_io
import LinkMutationStageValues

/-! Check each normal branch from stage_for_patch to its return, including
the lease refusal, metadata veto, absent working name, rename refusal,
moved-file check and both tracking calls. -/
namespace LinkPatch.Mutation.Stage
open Aeneas.Control Control_bald_output_io

def entry : Code := ⟨fn_stageForPatch,data_fn_stageForPatch⟩
def stage : Code := ⟨fn_stage,data_fn_stage⟩

def input : Env V := [("_1",.path),("_2",.file),("_3",.tx),("_4",.mode)]
def args : Env V := ("_5",.peers) :: input
def guarded : Env V := ("_56",.token) :: args
def moving : Env V := ("_65",.working) :: guarded

def wrapper (c : Code) : Option Unit := do
  let s ← machine.path c { env := input } 0 1 .ret
  s.check [("_0",.wrapper)] [.wrapper]

def finish (c : Code) (s : State V) (result : V) (effects : List V) : Option Unit := do
  let done ← machine.path c s 122 122 .ret
  done.check [("_0",result)] effects

def lease (c : Code) : Option Unit := do
  let platform ← machine.path c {env := args} 0 0 (branch "_6" 1 24)
  platform.check [("_6",.linux)]
  let opened ← machine.path c platform 1 2
    (.switch (.variant "_7") [("core::result::Result::Err",3)] (some 22))
  opened.check [("_7",.lease)] [.lease]
  let busy ← machine.path c opened 3 13 (.jump 122)
  finish c busy .denied [.lease]
  let allowed ← machine.path c opened 22 25 (branch "_29" 26 114)
  allowed.check (("_29",.reusable)::args) [.lease,.reusable]
  let denied ← machine.path c allowed 114 121 (.jump 122)
  finish c denied .denied [.lease,.reusable]

def reserve (c : Code) : Option Unit := do
  let free ← machine.path c {env := args} 26 28 (checked "_49" 29 102)
  free.check [("_49",.untracked)] [.uniquePath]
  let duplicate ← machine.path c free 102 105 (.jump 122)
  finish c duplicate .fault [.uniquePath]
  let lock ← machine.path c free 29 32 (checked "_57" 33 89)
  lock.check [("_57",.acquired)] [.uniquePath,.change]
  let blocked ← machine.path c lock 89 93 (.jump 122)
  finish c blocked .fault [.uniquePath,.change]
  let target ← machine.path c lock 33 36 (present "_62" 37 80)
  target.check (("_62",.workingPath)::guarded) [.uniquePath,.change,.workingPath]

def direct (c : Code) (s : State V) (path : List V) : Option Unit := do
  let tracked ← machine.path c s 80 84 (.jump 122)
  finish c tracked .direct (path ++ [.released,.direct])

def rename (c : Code) : Option Unit := do
  let source : State V := {env := ("_62",.workingPath)::guarded}
  direct c source []
  let attempt ← machine.path c source 37 39 (branch "_66" 40 71)
  attempt.check (("_66",.ok)::moving) [.renamed]
  let denied ← machine.path c attempt 71 73 (.jump 80)
  direct c denied [.renamed]

def working (c : Code) : Option Unit := do
  let moved ← machine.path c {env := moving} 40 44 (checked "_71" 45 56)
  moved.check [("_71",.verified)] [.same]
  let changed ← machine.path c moved 56 62 (.jump 93)
  let err ← machine.path c changed 93 93 (.jump 122)
  finish c err .fault [.same]
  let saved ← machine.path c moved 45 51 (.jump 60)
  let value ← machine.path c saved 60 62 (.jump 93)
  let done ← machine.path c value 93 93 (.jump 122)
  finish c done .tracked [.same,.staged,.released,.tracked]

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def ready (e c : Code) : Option Unit := do
  wrapper e
  lease c
  reserve c
  rename c
  working c

theorem entered : wrapper entry = some () := by decide +kernel
theorem leased : lease stage = some () := by decide +kernel
theorem reserved : reserve stage = some () := by decide +kernel
theorem renamed : rename stage = some () := by decide +kernel
theorem moved : working stage = some () := by decide +kernel

theorem decoded : ready entry stage = some () := by
  rw [ready,entered,leased,reserved,renamed,moved]
  rfl

end LinkPatch.Mutation.Stage
#print axioms LinkPatch.Mutation.Stage.decoded
