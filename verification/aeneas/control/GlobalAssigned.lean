import GlobalStored

/-! Final slot and result for a single invocation. A COMMON read leaves the address from layout intact. -/
open Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def cleared : Assignment := ⟨.ok,.zero⟩

namespace Dynamic

def effect (q : Tests) : Assignment :=
  if q.bit "_179" && q.bit "_183" then cleared else ⟨.ok,.dynamic⟩

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected effect
  cases q.bit "_179" <;> cases q.bit "_183" <;> rfl

end Dynamic

namespace Linker

def effect (q : Tests) : Assignment :=
  if q.bit "_207" then cleared
  else if q.variant "_213" then ⟨.failed,.previous⟩
  else if q.variant "_240" then ⟨.ok,.linker⟩ else ⟨.failed,.previous⟩

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected provided effect
  (repeat' split) <;> rfl

theorem avoidsRetry (q : Tests) : (effect q).status ≠ .retry := by
  unfold effect
  (repeat' split) <;> decide

end Linker

namespace Weak

def effect (q : Tests) : Assignment :=
  if q.bit "_129" || (q.bit "_134" && q.bit "_135") || q.bit "_142" then cleared
  else if q.bit "_148" && q.bit "_153" && q.bit "_155" then ⟨.retry,.previous⟩
  else cleared

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected active retry effect
  cases q.bit "_129" <;> cases q.bit "_134" <;> cases q.bit "_135" <;> cases q.bit "_142" <;>
    first | rfl | (cases q.bit "_148" <;> cases q.bit "_153" <;> cases q.bit "_155" <;> rfl)

end Weak

def assigned : Kind → Tests → Assignment
  | .section => Section.effect
  | .common => fun _ => ⟨.ok,.previous⟩
  | .linker => Linker.effect
  | .absolute => fun _ => ⟨.ok,.absolute⟩
  | .weak => Weak.effect
  | .deferred | .discarded => fun _ => cleared
  | .dynamic => Dynamic.effect

theorem interpreted (k : Kind) (q : Tests) : decode (outcome k q) = some (assigned k q) := by
  cases k with
  | «section» => exact Section.stored q
  | linker => exact Linker.stored q
  | weak => exact Weak.stored q
  | dynamic => exact Dynamic.stored q
  | _ => rfl

theorem stored {q : Tests} {xs : List Event} (run : Trace compiled q.ask 0 xs) :
    decode xs = some (assigned q.kind q) := by
  rw [(traced_iff q xs).mp run]
  exact interpreted _ _

#print axioms stored

end GlobalEffects
