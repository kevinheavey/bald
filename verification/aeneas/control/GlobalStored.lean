import GlobalDefinitionRoutes

/-! Interpret the assignment events in order. A computed value
must come from the corresponding observed read. Keep the old slot
across failures before a write and keep the new slot across later
failures. A redirect is only valid immediately before re-entry. -/
open Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

inductive Word where
  | previous | zero | section | frame | stub | absolute | linker | plt | copy
  deriving DecidableEq, Repr

inductive End where
  | ok | failed | retry
  deriving DecidableEq, Repr

structure Assignment where
  status : End
  slot : Word
  deriving DecidableEq, Repr

def source : Source → Option Input → Option Word
  | .zero, _ => some .zero
  | .absolute, _ => some .absolute
  | .computed, some .section => some .section
  | .computed, some .frame => some .frame
  | .stub, some .stub => some .stub
  | .linker, some .linker => some .linker
  | .plt, some .plt => some .plt
  | .copy, some .plt => some .copy
  | _, _ => none

def interpret (slot : Word) (last : Option Input) : List Event → Option Assignment
  | [.success] => some ⟨.ok,slot⟩
  | [.error] => some ⟨.failed,slot⟩
  | [.redirect,.recur] => some ⟨.retry,slot⟩
  | .read i :: rest => interpret slot (some i) rest
  | .set src :: rest => do interpret (← source src last) none rest
  | _ => none

def decode := interpret .previous none

namespace Section

def tlsStatus (q : Tests) : End :=
  if q.answer (.value "copy _173") then if q.variant "_176" then .ok else .failed else .ok

def outputStatus (q : Tests) : End :=
  if q.variant "_18" then
    if q.bit "_115" then .ok
    else if q.bit "_120" then tlsStatus q
    else if q.bit "_133" then if q.variant "_140" then tlsStatus q else .failed
    else tlsStatus q
  else .failed

def status (q : Tests) : End :=
  if q.bit "_96" then
    if q.bit "_100" then if q.variant "_101" then tlsStatus q else .failed
    else if q.bit "_108" then tlsStatus q
    else outputStatus q
  else .ok

def result (q : Tests) (picked : Word) : Assignment :=
  ⟨status q,if q.bit "_82" && q.variant "_85" then .stub else picked⟩

def via (q : Tests) (picked : Word) (ok : Bool) : Assignment :=
  if ok then result q picked else ⟨.failed,.previous⟩

def effect (q : Tests) : Assignment :=
  if q.bit "_32" then ⟨.ok,.zero⟩
  else if q.variant "_18" && q.bit "_39" then via q .frame (q.variant "_42")
  else via q .section (q.variant "_53")

private theorem tlsEq (q : Tests) (slot : Word) :
    interpret slot none (tls q) = some ⟨tlsStatus q,slot⟩ := by
  unfold tls tlsStatus
  (repeat' split) <;> rfl

private theorem outputEq (q : Tests) (slot : Word) :
    interpret slot none (output q) = some ⟨outputStatus q,slot⟩ := by
  unfold output outputStatus
  (repeat' split) <;> first | rfl | exact tlsEq q slot

private theorem recordedEq (q : Tests) (slot : Word) :
    interpret slot none (record q) = some ⟨status q,slot⟩ := by
  unfold record status
  (repeat' split) <;> first | rfl | exact tlsEq q slot | exact outputEq q slot

private theorem writeEq (q : Tests) (i : Input) (slot : Word) (h : source .computed (some i) = some slot) :
    interpret .previous (some i) (assigned q) = some (result q slot) := by
  unfold assigned result
  cases q.bit "_82" <;> cases q.variant "_85" <;>
    simp [interpret,h,recordedEq] <;> rfl

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  have normal : decode (ordinary q) = some (via q .section (q.variant "_53")) := by
    unfold ordinary via
    split
    · exact writeEq q .section .section rfl
    · rfl
  have special : decode (frame q) = some (via q .frame (q.variant "_42")) := by
    unfold frame via
    split
    · exact writeEq q .frame .frame rfl
    · rfl
  unfold expected effect
  cases q.bit "_32" <;> cases q.variant "_18" <;> cases q.bit "_39" <;>
    first | exact normal | exact special | rfl

end Section
end GlobalEffects
