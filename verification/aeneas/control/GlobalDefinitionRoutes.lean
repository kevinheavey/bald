import GlobalDynamicRoute

/-! Resolve linker-defined names, then dispatch the original
Definition. Each resulting list describes one compiled invocation.
A recursive call is an event in its caller's trace. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Linker

def provided (q : Tests) : List Event :=
  [.read .linker] ++ if q.variant "_240" then [.set .linker,.success] else [.error]

def expected (q : Tests) : List Event :=
  if q.bit "_207" then [.set .zero,.success] -- a table or header that the image lacks
  else if q.variant "_213" then [.error] -- unplaced start/stop
  else provided q

theorem route : Delivers graph 87 expected := by
  have store := either 117 [Event.set .linker] (.value "move _259") success
  have value : Delivers graph 110 provided :=
    emit 110 [Event.read .linker] (choose 112 (.variant "_240") store error)
  exact choose 87 (.value "move _207") zero (choose 90 (.variant "_213") error value)

end Linker

def entry : Kind → Nat
  | .section => 8
  | .common => 80
  | .linker => 87
  | .absolute => 135
  | .weak => 142
  | .deferred => 172
  | .discarded => 9
  | .dynamic => 178

def outcome : Kind → Tests → List Event
  | .section => Section.expected
  | .common => fun _ => [.read .common,.success]
  | .linker => Linker.expected
  | .absolute => fun _ => [.set .absolute,.success]
  | .weak => Weak.expected
  | .deferred | .discarded => fun _ => [.set .zero,.success]
  | .dynamic => Dynamic.expected

theorem route (k : Kind) : Delivers graph (entry k) (outcome k) := by
  cases k with
  | «section» => exact Section.route
  | common => exact emit 80 [Event.read .common] (either 81 [] (.value "move _104") success)
  | linker => exact Linker.route
  | absolute => exact either 135 [Event.set .absolute] (.value "move _117") success
  | weak => exact Weak.route
  | deferred => exact either 172 [Event.set .zero] (.value "move _169") success
  | discarded => exact zero
  | dynamic => exact Dynamic.route

theorem dispatches (q : Tests) : Trace compiled q.ask 0 (outcome q.kind q) := by
  have first : successor q.ask dispatch = some (entry q.kind) := by
    obtain ⟨k,answers⟩ := q
    cases k <;> rfl
  exact (equivalent q _).mpr (.step (events := []) (show graph 0 = some ([],dispatch) by rfl)
    first (route q.kind q))

theorem traced_iff (q : Tests) (xs : List Event) :
    Trace compiled q.ask 0 xs ↔ xs = outcome q.kind q :=
  ⟨fun h => h.unique (dispatches q), fun h => h.symm ▸ dispatches q⟩

#print axioms traced_iff

end GlobalEffects
