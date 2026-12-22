import LinkWindowDriverState

/-! Traverse the two captured loops once each, using the back-edge
bindings as invariants. The first loop never borrows a worker slice.
Only the exit of the second loop submits the accumulated pieces. -/
namespace LinkPatch.Driver
open Aeneas.Control Control_bald_output_patch_windows

def driver : Code := ⟨fn_parallel,data_fn_parallel⟩

def args : Env := [("_1",.par),("_2",.output),("_3",.ops)]

def gate (m : Code) : Option Nat := do
  let a ← m.path {env := args} 0 1 (branch "_4" 2 3)
  a.expect [("_4",.small)]
  let b ← m.path a 3 5 (branch "_7" 6 7)
  b.expect [("_7",.outside)]
  let c ← m.path b 7 8 (branch "_10" 9 11)
  let some (.tooFew workers) := c.env.lookup "_10" | none
  let start ← m.path c 11 14 (.jump 15)
  start.expect ([("_12",.active),("_15",.zero),("_18",.it)] ++ args)
  return workers

def empty : State := {env := []}

def refuses (m : Code) : Option Unit := do
  -- The three initial checks converge on a shared false return.
  for pc in [2,6,9] do
    (← m.path empty pc pc (.jump 10)).expect []
  (← m.path empty 10 10 (.jump 75)).expect [("_0",.flag false)]
  for b in [false,true] do
    let state : State := {env := [("_0",.flag b)]}
    (← m.path state 75 75 .ret).expect state.env
  -- All later exits pass through vector or iterator destruction.
  (← m.path empty 59 59 (.jump 72)).expect [("_0",.flag false)]
  (← m.path empty 65 65 (.jump 71)).expect []
  (← m.path empty 70 71 (.jump 72)).expect [("_0",.flag false)]
  let denied : State := {env := [("_0",.flag false)]}
  (← m.path denied 72 74 (.jump 75)).expect denied.env
  (← m.path denied 73 74 (.jump 75)).expect denied.env
  for pc in [26,57] do
    (← m.path empty pc pc (.jump 73)).expect [("_0",.flag false)]

def operation : Exit := .switch (.variant "(*_22)")
  [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",59),
   ("bald_output_patch_validate::ValidatedPatchOperation::Window",60),
   ("bald_output_patch_validate::ValidatedPatchOperation::Gaps",59),
   ("bald_output_patch_validate::ValidatedPatchOperation::FieldWrite",59),
   ("bald_output_patch_validate::ValidatedPatchOperation::Resize",59)] none

def scan : State := {env := [("_12",.active),("_15",.copied),("_18",.it)] ++ args}

def loop (m : Code) : Option State := do
  let top ← m.path scan 15 16 (casesOf "_19" 17 58)
  top.expect (("_19",.next)::scan.env) [.next]
  return top

def filter (m : Code) : Option Unit := do
  let top ← loop m
  let item ← m.path top 58 58 operation
  item.expect [("_22",.op)] [.next]
  let window ← m.path item 60 64 (branch "_25" 65 66)
  window.expect [("_25",.slack)] [.next]
  let bounded ← m.path window 66 69 (branch "_32" 70 76)
  bounded.expect [("_32",.past)] [.next]
  let test ← m.path bounded 76 85 (branch "_50" 86 87)
  test.expect [("_50",.empty)] [.next,.total]
  let skipped ← m.path test 86 86 (.jump 89)
  let queued ← m.path test 87 88 (.jump 89)
  let invariant := [("_12",Value.active),("_15",.total),("_18",.it)] ++ args
  (← m.path skipped 89 89 (.jump 15)).expect invariant [.next,.total]
  (← m.path queued 89 89 (.jump 15)).expect invariant [.next,.total,.enqueue]

def prepare (m : Code) : Option Unit := do
  let top ← loop m
  let budget ← m.path top 17 19 (branch "_56" 20 57)
  budget.expect [("_56",.enough)] [.next]
  let sorted ← m.path budget 20 25 (branch "_65" 26 27)
  sorted.expect [("_65",.overlap)] [.next,.sort,.overlap]
  let pieces ← m.path sorted 27 30 (.jump 31)
  pieces.expect [("_1",.par),("_72",.pieces),("_75",.output),("_76",.zero),("_79",.iter)]
    [.next,.sort,.overlap]

def partition (m : Code) : Option Unit := do
  let fixed : Env := [("_1",.par),("_72",.pieces),("_79",.iter)]
  let invariant : State := {env := [("_75",.remaining),("_76",.cursor)] ++ fixed}
  let step ← m.path invariant 31 32 (casesOf "_80" 33 44)
  step.expect (("_80",.item)::invariant.env) [.item]
  let more ← m.path step 44 48 (.jump 31)
  more.expect ([("_75",.tail),("_76",.hi)] ++ fixed) [.item,.cut,.save]
  let done ← m.path step 33 39 (.jump 75)
  done.expect [("_0",.flag true)] [.item,.launched]

def project (m : Code) : Option Nat := do
  closures
  refuses m
  filter m
  prepare m
  partition m
  gate m

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem entered : gate driver = some 2 := by decide +kernel
theorem declined : refuses driver = some () := by decide +kernel
theorem selected : filter driver = some () := by decide +kernel
theorem ordered : prepare driver = some () := by decide +kernel
theorem assigned : partition driver = some () := by decide +kernel

theorem projected : project driver = some 2 := by
  simp [project,helpers,declined,selected,ordered,assigned,entered]

end LinkPatch.Driver
