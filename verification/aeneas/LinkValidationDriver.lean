import Control_bald_output_patch_validate
import LinkValidationDriverValues

/-! The empty auxiliary queues and successful preliminary guards lead
to iteration over plan.files, preserving PatchFile::outputs order. At
the end Rust sorts the *destinations*, leaving the operations in order.
Two overlapping neighbors cause rejection before returning the plan. -/
namespace LinkPatch.Validation.Driver
open Mutation Control_bald_output_patch_validate

def program : Code := ⟨fn_validate,data_fn_validate⟩
def key : Code := ⟨fn_sort,data_fn_sort⟩
def overlap : Code := ⟨fn_overlap,data_fn_overlap⟩

def input : Env V := [("_1",.map),("_2",.plan)]
def base : Env V := [("_16",.destinations),("_28",.fixes),("_93",.operations)] ++ input
def files : Env V := ("_106",.cursor)::base

def start (c : Code) : Option Unit := do
  let pending ← machine.path c {env := input} 0 2 (checked "_3" 3 907)
  pending.check [("_3",.clean)] [.pending]
  let allowed ← machine.path c pending 3 6 (checked "_9" 7 895)
  allowed.check [("_9",.accepted)] [.pending,.loader]
  let originals ← machine.path c allowed 7 12 (checked "_18" 13 879)
  originals.check [("_18",.codes)] [.pending,.loader,.originalWrites]
  let repaired ← machine.path c originals 13 18 (checked "_29" 19 864)
  let early : List V := [.pending,.loader,.originalWrites,.repairWrites]
  repaired.check [("_29",.fixed)] early
  let test ← machine.path c repaired 19 26 (branch "_49" 27 28)
  test.check [("_49",.empty)] early
  let clear ← machine.path c test 27 27 (.jump 48)
  let loop ← machine.path c clear 48 54 (.jump 55)
  loop.check files (early ++ [.operations,.cursor])

def iterations (c : Code) : Option Unit := do
  let more ← machine.path c {env := files} 55 56 (casesOf "_107" 57 197)
  more.check (("_107",.next)::files) [.next]
  let current ← machine.path c more 197 199 (.jump 200)
  let active : Env V := [("_110",.file),("_114",.rows)] ++ files
  current.check active [.next,.outputs,.rows]
  let item ← machine.path c current 200 201 (casesOf "_115" 202 203)
  item.check (("_115",.row)::active) [.next,.outputs,.rows,.row]
  let advance ← machine.path c item 202 202 (.jump 55)
  advance.check files [.next,.outputs,.rows,.row]

def order (c : Code) : Option Unit := do
  let done ← machine.path c {env := base} 57 58 (present "_595" 59 126)
  done.check [("_595",.item)] [.item]
  let id ← machine.path c done 126 130 (checked "_649" 131 182)
  id.check [("_649",.built)] [.item,.built]
  let check ← machine.path c id 131 137 (branch "_664" 138 143)
  check.check (("_664",.overlap)::("_648",.buildId)::base) [.item,.built,.sorted,.pairs,.overlap]

def reject (c : Code) : Option Unit := do
  let no ← machine.path c {env := []} 138 142 (.jump 186)
  let err ← machine.path c no 186 186 (.jump 789)
  let a ← machine.path c err 789 791 (.jump 850)
  let b ← machine.path c a 850 851 (.jump 868)
  let d ← machine.path c b 868 868 (.jump 883)
  let f ← machine.path c d 883 884 (.jump 911)
  let done ← machine.path c f 911 911 .ret
  done.check [("_0",.failure)]

def finish (c : Code) : Option Unit := do
  let clean ← machine.path c {env := ("_648",.buildId)::base} 143 143 (present "_648" 144 157)
  let result ← machine.path c clean 157 173 (.jump 911)
  let done ← machine.path c result 911 911 .ret
  done.check [("_0",.done)] [.repairsDone,.rewritesDone]

def compare (k o : Code) : Option Unit := do
  let s : State V := {env := [("_2",.arg)]}
  let less ← machine.path k s 0 0 .ret
  less.check [("_0",.keyPair)]
  let pair ← machine.path o s 0 0 .ret
  pair.check [("_0",.overlap)]

def ready (c k o : Code) : Option Unit := do
  start c
  iterations c
  order c
  reject c
  finish c
  compare k o

set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

theorem decoded : ready program key overlap = some () := by decide +kernel

end LinkPatch.Validation.Driver
#print axioms LinkPatch.Validation.Driver.decoded
