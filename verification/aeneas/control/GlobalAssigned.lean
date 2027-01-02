import GlobalStored

/-! Final slot and result for a single invocation. A COMMON read leaves the address from layout intact. -/
open Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def cleared : Assignment := ⟨.ok,.zero⟩

namespace Dynamic

def effect (q : Tests) : Assignment :=
  if q.bit "_180" && q.bit "_184" then cleared else ⟨.ok,.dynamic⟩

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected effect
  cases q.bit "_180" <;> cases q.bit "_184" <;> rfl

end Dynamic

namespace Linker

def effect (q : Tests) : Assignment :=
  if q.bit "_208" then cleared
  else if q.variant "_214" then ⟨.failed,.previous⟩
  else if q.variant "_241" then ⟨.ok,.linker⟩ else ⟨.failed,.previous⟩

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected provided effect
  (repeat' split) <;> rfl

theorem avoidsRetry (q : Tests) : (effect q).status ≠ .retry := by
  unfold effect
  (repeat' split) <;> decide

end Linker

namespace Weak

def effect (q : Tests) : Assignment :=
  if q.bit "_130" || (q.bit "_135" && q.bit "_136") || q.bit "_143" then cleared
  else if q.bit "_149" && q.bit "_154" && q.bit "_156" then ⟨.retry,.previous⟩
  else cleared

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected active retry effect
  cases q.bit "_130" <;> cases q.bit "_135" <;> cases q.bit "_136" <;> cases q.bit "_143" <;>
    first | rfl | (cases q.bit "_149" <;> cases q.bit "_154" <;> cases q.bit "_156" <;> rfl)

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
