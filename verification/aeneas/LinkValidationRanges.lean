import Control_bald_output_patch_validate
import LinkValidationRangeValues

/-! Every exit of section_output, section_slot, checked_end and the
inclusive end comparison used by the filter on checked_add. -/
namespace LinkPatch.Validation.Bounds
open Mutation Control_bald_output_patch_validate

def output : Code := ⟨fn_output,data_fn_output⟩
def slot : Code := ⟨fn_slot,data_fn_slot⟩
def ending : Code := ⟨fn_checked,data_fn_checked⟩
def bound : Code := ⟨fn_bound,data_fn_bound⟩

def checkEnd (c f : Code) : Option Unit := do
  let s : State V := {env := [("_1",.start),("_2",.len),("_3",.limit),("_4",.label)]}
  let endAt ← machine.path c s 0 3 .ret
  endAt.check [("_0",.checkedSum)] [.sum,.filtered,.checkedSum]
  let test ← machine.path f {env := [("_1",.closureBound),("_2",.sumArg)]} 0 0 .ret
  test.check [("_0",.within)]

def returnOutput (c : Code) (s : State V) (v : V) (events : List V := []) : Option Unit := do
  let done ← machine.path c s 56 56 .ret
  done.check [("_0",v)] events

def extent (c : Code) : Option Unit := do
  let s : State V := {env := [("_1",.maybe),("_2",.size),("_3",.limit)]}
  let placed ← machine.path c s 0 0 (present "_1" 1 55)
  let skipped ← machine.path c placed 55 56 .ret
  skipped.check [("_0",.unplaced)]
  let base ← machine.path c placed 1 4 (checked "_7" 5 41)
  base.check [("_7",.gotBase)]
  let err ← machine.path c base 41 45 (.jump 56)
  returnOutput c err .error
  let len ← machine.path c base 5 9 (checked "_16" 10 28)
  len.check [("_16",.gotSize)]
  let fail ← machine.path c len 28 32 (.jump 45)
  returnOutput c (← machine.path c fail 45 45 (.jump 56)) .error
  let limit ← machine.path c len 10 13 (checked "_25" 14 16)
  limit.check [("_25",.gotEnd)] [.endChecked]
  let out ← machine.path c limit 14 15 (.jump 56)
  returnOutput c out .placed [.endChecked]
  let bad ← machine.path c limit 16 19 (.jump 32)
  let next ← machine.path c bad 32 32 (.jump 45)
  returnOutput c (← machine.path c next 45 45 (.jump 56)) .error [.endChecked]

def reserve (c : Code) : Option Unit := do
  let s : State V := {env := [("_1",.out),("_2",.tail),("_3",.limit)]}
  let tail ← machine.path c s 0 3 (checked "_5" 4 24)
  tail.check [("_5",.gotTail)]
  let fail ← machine.path c tail 24 29 .ret
  fail.check [("_0",.error)]
  let len ← machine.path c tail 4 9 (checked "_14" 10 12)
  len.check [("_14",.gotSlot)] [.width,.slotChecked]
  let bad ← machine.path c len 12 15 (.jump 28)
  let failed ← machine.path c bad 28 29 .ret
  failed.check [("_0",.error)] [.width,.slotChecked]
  let slot ← machine.path c len 10 11 (.jump 29)
  let done ← machine.path c slot 29 29 .ret
  done.check [("_0",.reserved)] [.width,.slotChecked]

def ready (endAt f out room : Code) : Option Unit := do
  checkEnd endAt f
  extent out
  reserve room

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem ends : checkEnd ending bound = some () := by decide +kernel
theorem placed : extent output = some () := by decide +kernel
theorem slotted : reserve slot = some () := by decide +kernel

theorem decoded : ready ending bound output slot = some () := by
  rw [ready,ends,placed,slotted]
  rfl

end LinkPatch.Validation.Bounds
#print axioms LinkPatch.Validation.Bounds.decoded
