import GlobalStored

/-! Final slot and result for a single invocation. In particular,
copy storage can only supply an address when the PLT lookup misses.
A COMMON read leaves the address from layout intact. -/
open Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def cleared : Assignment := ⟨.ok,.zero⟩

namespace Dynamic

def address (q : Tests) : Word :=
  if q.bit "_454" then .plt
  else if q.bit "_455" then .zero
  else if q.bit "_456" then .zero
  else if q.bit "_457" then .plt
  else if q.bit "_460" then if q.bit "_465" then .plt else .zero
  else if q.bit "_463" then if q.bit "_465" then .plt else .zero
  else .zero

def selected (q : Tests) : Word :=
  if q.variant "(*_420)" then
    if q.variant "_442" then address q
    else if q.variant "_479" then .copy else .zero
  else .zero

def effect (q : Tests) : Assignment :=
  if q.bit "_402" && q.bit "_406" then cleared else ⟨.ok,selected q⟩

private theorem addressEq (q : Tests) : interpret .zero (some .plt) (plt q) = some ⟨.ok,address q⟩ := by
  unfold plt arch nonPie address
  (repeat' split) <;> rfl

private theorem activeEq (q : Tests) : decode (active q) = some ⟨.ok,selected q⟩ := by
  unfold active withInfo selected
  (repeat' split) <;> first | rfl | exact addressEq q

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected effect
  cases q.bit "_402" <;> cases q.bit "_406" <;> first | rfl | exact activeEq q

end Dynamic

namespace Linker

def resolved (q : Tests) : Assignment :=
  if q.variant "_623" then ⟨.ok,.linker⟩ else ⟨.failed,.previous⟩

def checkRef (q : Tests) : Assignment :=
  if q.bit "_552" then cleared
  else if q.variant "_563.0" then
    if q.answer (.value "copy _563.1") then resolved q
    else if q.variant "(_563.0 as variant core::option::Option::Some)._0" then
      if q.bit "_568" then ⟨.failed,.previous⟩ else resolved q
    else resolved q
  else resolved q

def table (q : Tests) : Assignment :=
  if q.bit "_540" then if q.bit "_545" then checkRef q else cleared
  else checkRef q

def effect (q : Tests) : Assignment :=
  if q.bit "_524" then
    if q.bit "_529" then
      if q.bit "_531" then if q.bit "_533" then table q else cleared
      else table q
    else table q
  else table q

private theorem resolvedEq (q : Tests) : decode (provided q) = some (resolved q) := by
  unfold provided resolved
  split <;> rfl

private theorem checkedEq (q : Tests) : decode (checked q) = some (checkRef q) := by
  unfold checked fileRef checkRef
  (repeat' split) <;> first | rfl | exact resolvedEq q

private theorem tableEq (q : Tests) : decode (plt q) = some (table q) := by
  unfold plt table
  (repeat' split) <;> first | rfl | exact checkedEq q

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected got effect
  (repeat' split) <;> first | rfl | exact tableEq q

theorem avoidsRetry (q : Tests) : (effect q).status ≠ .retry := by
  have base : (resolved q).status ≠ .retry := by unfold resolved; split <;> decide
  have ref : (checkRef q).status ≠ .retry := by
    unfold checkRef
    (repeat' split) <;> first | exact base | decide
  have t : (table q).status ≠ .retry := by
    unfold table
    (repeat' split) <;> first | exact ref | decide
  unfold effect
  (repeat' split) <;> first | exact t | decide

end Linker

namespace Weak

def effect (q : Tests) : Assignment :=
  if q.bit "_264" || (q.bit "_269" && q.bit "_270") || q.bit "_277" then cleared
  else if q.bit "_283" && q.bit "_288" && q.bit "_290" then ⟨.retry,.previous⟩
  else cleared

theorem stored (q : Tests) : decode (expected q) = some (effect q) := by
  unfold expected active retry effect
  cases q.bit "_264" <;> cases q.bit "_269" <;> cases q.bit "_270" <;> cases q.bit "_277" <;>
    first | rfl | (cases q.bit "_283" <;> cases q.bit "_288" <;> cases q.bit "_290" <;> rfl)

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
