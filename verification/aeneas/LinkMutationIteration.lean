import LinkMutationStart
import Control_bald_output_patch_windows

/-! Check every edge in one loop iteration. Both back edges preserve
the receiver, the parallel result and the dirty list. Each operation is
written by write_operation, except for a window that parallel_windows
already wrote, and each is recorded by note_written. The second loop
ignores both Windows and Gaps. Its only mutation arm is CodeRewrites. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control Control_bald_output_patch

def writer : Code :=
  ⟨Control_bald_output_patch_windows.fn_write,Control_bald_output_patch_windows.data_fn_write⟩
def fill : Code :=
  ⟨Control_bald_output_patch_windows.fn_refill,Control_bald_output_patch_windows.data_fn_refill⟩
def recorder : Code := ⟨fn_note,data_fn_note⟩

/-- A match over the five kinds of operation. -/
def kinds (place : String) (rewrites window gaps field resize : Nat) : Exit :=
  .switch (.variant place)
    [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",rewrites),
     ("bald_output_patch_validate::ValidatedPatchOperation::Window",window),
     ("bald_output_patch_validate::ValidatedPatchOperation::Gaps",gaps),
     ("bald_output_patch_validate::ValidatedPatchOperation::FieldWrite",field),
     ("bald_output_patch_validate::ValidatedPatchOperation::Resize",resize)] none

def current : Env V := ("_98",.op) :: registers

def choose (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 45 46 (casesOf "_95" 47 147)
  s.check (("_95",.next) :: registers) [.next]
  let t ← machine.path c s 147 147 (kinds "(*_98)" 148 170 173 173 173)
  t.check current [.next]
  let u ← machine.path c t 170 170 (branch "_114" 171 172)
  u.check (("_114",.handled) :: current) [.next]

def parallel (c : Code) : Option Unit := do
  let s ← machine.path c {env := current} 171 171 (.jump 176)
  let t ← machine.path c s 176 177 (.jump 45)
  t.check registers [.recorded]

def sequential (c : Code) : Option Unit := do
  let s ← machine.path c {env := current} 172 175 (.jump 176)
  let t ← machine.path c s 176 177 (.jump 45)
  t.check registers [.wrote,.recorded]

def writing : Env V := [("_1",.mutable),("_2",.op),("_3",.slack)]
def recording : Env V := [("_1",.dirty),("_2",.op)]

def copyWindow (c : Code) : Option Unit := do
  let s ← machine.path c {env := writing} 0 0 (kinds "(*_2)" 1 2 12 29 31)
  let t ← machine.path c s 2 11 (.jump 47)
  let u ← machine.path c t 47 47 .ret
  u.check [("_0",.skip)] [.copied,.refill]

def recordWindow (c : Code) : Option Unit := do
  let s ← machine.path c {env := recording} 0 0 (kinds "(*_2)" 1 2 8 18 22)
  let t ← machine.path c s 2 7 (.jump 32)
  let u ← machine.path c t 32 32 .ret
  u.check [("_0",.skip)] [.extend]

def equalSlot (c : Code) : Option Unit := do
  let s ← machine.path c {env := [("_1",.slack),("_2",.mutable),("_3",.stop),("_4",.limit)]} 0 0
    (branch "_5" 1 2)
  s.check [("_5",.noSlack)]
  let t ← machine.path c s 1 1 (.jump 12)
  let u ← machine.path c t 12 12 .ret
  u.check [("_0",.skip)]

def terminal : Env V :=
  [("_7",.path),("_8",.file),("_9",.map),("_15",.buildId),("_85",.dirty)]

def rewrites (c : Code) : Option Unit := do
  let s ← machine.path c {env := registers} 47 48 (.jump 49)
  let invariant := ("_129",V.iter) :: terminal
  s.check invariant [.iter]
  let t ← machine.path c s 49 50 (casesOf "_130" 51 121)
  t.check (("_130",.next) :: invariant) [.iter,.next]
  let u ← machine.path c t 121 121 (.switch (.variant "(*_133)")
    [("bald_output_patch_validate::ValidatedPatchOperation::CodeRewrites",122)] (some 146))
  let v ← machine.path c u 146 146 (.jump 49)
  v.check (("_133",.op) :: invariant) [.iter,.next]
  let w ← machine.path c t 51 51 (present "_15" 52 88)
  w.check terminal [.iter,.next]

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem chooses : choose commit = some () := by decide +kernel
theorem skips : parallel commit = some () := by decide +kernel
theorem writes : sequential commit = some () := by decide +kernel
theorem copies : copyWindow writer = some () := by decide +kernel
theorem records : recordWindow recorder = some () := by decide +kernel
theorem noFill : equalSlot fill = some () := by decide +kernel
theorem preserves : rewrites commit = some () := by decide +kernel

end LinkPatch.Mutation.Commit
