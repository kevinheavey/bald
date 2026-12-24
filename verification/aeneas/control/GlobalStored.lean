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
  | previous | zero | section | frame | absolute | linker | dynamic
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
  | .linker, some .linker => some .linker
  | .dynamic, some .dynamic => some .dynamic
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

def status (q : Tests) : End :=
  if q.bit "_80" then if q.variant "_86" then .ok else .failed else .ok

def via (q : Tests) (picked : Word) (ok : Bool) : Assignment :=
  if ok then ⟨status q,picked⟩ else ⟨.failed,.previous⟩

def effect (q : Tests) : Assignment :=
  if q.bit "_29" then ⟨.ok,.zero⟩
  else if q.variant "_34" then via q .frame (q.variant "_37")
  else via q .section (q.variant "_48")

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected ordinary frame assigned record effect via status
  (repeat' split) <;> first | rfl | simp_all

end Section
end GlobalEffects
