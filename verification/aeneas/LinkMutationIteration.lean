import LinkMutationStart

/-! Check every edge in one loop iteration. Both back edges preserve
the receiver, the parallel result and both dirty interval roles. The
second loop ignores both Windows and Gaps. Its only mutation arm is CodeRewrites. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control Control_bald_output_patch

def dispatch : Exit :=
  .switch (.variant "(*_73)")
    [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",131),
     ("bald_output_patch_validate::ValidatedPatchOperation::Window",152),
     ("bald_output_patch_validate::ValidatedPatchOperation::Gaps",176),
     ("bald_output_patch_validate::ValidatedPatchOperation::FieldWrite",203),
     ("bald_output_patch_validate::ValidatedPatchOperation::Resize",209)] none

def choose (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 29 30 (casesOf "_70" 31 130)
  s.check (("_70",.next) :: registers) [.next]
  let t ← machine.path c s 130 130 dispatch
  let u ← machine.path c t 152 152 (branch "_87" 153 159)
  u.check (("_86",.patch) :: ("_87",.handled) :: registers) [.next]

def window : State V := {env := ("_86",.patch)::registers}

def parallel (c : Code) : Option Unit := do
  let s ← machine.path c window 153 158 (.jump 29)
  s.check registers [.extend]

def sequential (c : Code) : Option Unit := do
  let s ← machine.path c window 159 175 (.jump 232)
  let t ← machine.path c s 232 232 (.jump 29)
  t.check registers [.copied,.refill,.extend]

def equalSlot (c : Code) : Option Unit := do
  let s ← machine.path c {env := [("_2",.fillArgs)]} 0 0 (branch "_6" 1 2)
  s.check [("_6",.noSlack)]
  let t ← machine.path c s 1 1 (.jump 13)
  let u ← machine.path c t 13 13 .ret
  u.check [("_0",.skip)]

def terminal : Env V :=
  [("_6",.path),("_7",.file),("_8",.map),("_14",.buildId),("_60",.dirty)]

def rewrites (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 31 32 (.jump 33)
  let invariant := ("_248",V.iter) :: terminal
  s.check invariant [.iter]
  let t ← machine.path c s 33 34 (casesOf "_249" 35 105)
  t.check (("_249",.next) :: invariant) [.iter,.next]
  let u ← machine.path c t 105 105 (.switch (.variant "(*_252)")
    [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",106)] (some 129))
  let v ← machine.path c u 129 129 (.jump 33)
  v.check (("_252",.op) :: invariant) [.iter,.next]
  let w ← machine.path c t 35 35 (present "_14" 36 72)
  w.check terminal [.iter,.next]

def fill : Code := ⟨fn_fill,data_fn_fill⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem chooses : choose commit = some () := by decide +kernel
theorem skips : parallel commit = some () := by decide +kernel
theorem copies : sequential commit = some () := by decide +kernel
theorem noFill : equalSlot fill = some () := by decide +kernel
theorem preserves : rewrites commit = some () := by decide +kernel

end LinkPatch.Mutation.Commit
