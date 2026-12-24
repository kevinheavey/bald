import LinkMutationStart

/-! Check every edge in one loop iteration. Both back edges preserve
the receiver, the parallel result and both dirty interval roles. The
second loop ignores both Windows and Gaps. Its only mutation arm is CodeRewrites. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control Control_bald_output_patch

def dispatch : Exit :=
  .switch (.variant "(*_95)")
    [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",146),
     ("bald_output_patch_validate::ValidatedPatchOperation::Window",167),
     ("bald_output_patch_validate::ValidatedPatchOperation::Gaps",191),
     ("bald_output_patch_validate::ValidatedPatchOperation::FieldWrite",218),
     ("bald_output_patch_validate::ValidatedPatchOperation::Resize",224)] none

def choose (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 44 45 (casesOf "_92" 46 145)
  s.check (("_92",.next) :: registers) [.next]
  let t ← machine.path c s 145 145 dispatch
  let u ← machine.path c t 167 167 (branch "_109" 168 174)
  u.check (("_108",.patch) :: ("_109",.handled) :: registers) [.next]

def window : State V := {env := ("_108",.patch)::registers}

def parallel (c : Code) : Option Unit := do
  let s ← machine.path c window 168 173 (.jump 44)
  s.check registers [.extend]

def sequential (c : Code) : Option Unit := do
  let s ← machine.path c window 174 190 (.jump 247)
  let t ← machine.path c s 247 247 (.jump 44)
  t.check registers [.copied,.refill,.extend]

def equalSlot (c : Code) : Option Unit := do
  let s ← machine.path c {env := [("_2",.fillArgs)]} 0 0 (branch "_6" 1 2)
  s.check [("_6",.noSlack)]
  let t ← machine.path c s 1 1 (.jump 13)
  let u ← machine.path c t 13 13 .ret
  u.check [("_0",.skip)]

def terminal : Env V :=
  [("_7",.path),("_8",.file),("_9",.map),("_15",.buildId),("_82",.dirty)]

def rewrites (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 46 47 (.jump 48)
  let invariant := ("_270",V.iter) :: terminal
  s.check invariant [.iter]
  let t ← machine.path c s 48 49 (casesOf "_271" 50 120)
  t.check (("_271",.next) :: invariant) [.iter,.next]
  let u ← machine.path c t 120 120 (.switch (.variant "(*_274)")
    [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",121)] (some 144))
  let v ← machine.path c u 144 144 (.jump 48)
  v.check (("_274",.op) :: invariant) [.iter,.next]
  let w ← machine.path c t 50 50 (present "_15" 51 87)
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
