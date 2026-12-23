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
  [.read .linker] ++ if q.variant "_630" then [.set .linker,.success] else [.error]

def fileRef (q : Tests) : List Event :=
  if q.variant "(_570.0 as variant core::option::Option::Some)._0" then
    if q.bit "_575" then [.error] else provided q -- unplaced start/stop
  else provided q

def checked (q : Tests) : List Event :=
  if q.bit "_559" then [.set .zero,.success] -- missing header
  else if q.variant "_570.0" then
    if q.answer (.value "copy _570.1") then provided q else fileRef q -- shared
  else provided q

def plt (q : Tests) : List Event :=
  if q.bit "_547" then if q.bit "_552" then checked q else [.set .zero,.success]
  else checked q

def got (q : Tests) : List Event :=
  if q.bit "_538" then if q.bit "_540" then plt q else [.set .zero,.success]
  else plt q

def expected (q : Tests) : List Event :=
  if q.bit "_531" then if q.bit "_536" then got q else plt q
  else plt q

private theorem lookup : Delivers graph 220 checked := by
  have store := emit 380 [Event.set .linker] success
  have value : Delivers graph 267 provided :=
    emit 267 [Event.read .linker] (choose 269 (.variant "_630") store error)
  have unplaced := choose 230 (.value "move _575") error value
  have file : Delivers graph 227 fileRef :=
    choose 227 (.variant "(_570.0 as variant core::option::Option::Some)._0") unplaced value
  have shared := choose 226 (.value "copy _570.1") value file
  have strong := choose 225 (.variant "_570.0") shared value
  exact choose 220 (.value "move _559") zero strong

theorem route : Delivers graph 196 expected := by
  have hasPlt := choose 214 (.value "move _552") lookup zero
  have pltName : Delivers graph 211 plt := choose 211 (.value "move _547") hasPlt lookup
  have hasGotPlt := choose 203 (.value "move _540") pltName zero
  have dynamic : Delivers graph 200 got := choose 200 (.value "move _538") hasGotPlt pltName
  have gotSection := choose 198 (.value "move _536") dynamic pltName
  exact choose 196 (.value "move _531") gotSection pltName

end Linker

def entry : Kind → Nat
  | .section => 9
  | .common => 186
  | .linker => 196
  | .absolute => 412
  | .weak => 425
  | .deferred | .discarded => 618
  | .dynamic => 526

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
  | common => exact emit 186 [Event.read .common] success
  | linker => exact Linker.route
  | absolute => exact emit 412 [Event.set .absolute] success
  | weak => exact Weak.route
  | deferred | discarded => exact clear
  | dynamic => exact Dynamic.route

theorem dispatches (q : Tests) : Trace compiled q.ask 0 (outcome q.kind q) := by
  have first : successor q.ask dispatch = some (entry q.kind) := by
    obtain ⟨k,answers,endian⟩ := q
    cases k <;> rfl
  exact (equivalent q _).mpr (.step (events := []) (show graph 0 = some ([],dispatch) by rfl)
    first (route q.kind q))

theorem traced_iff (q : Tests) (xs : List Event) :
    Trace compiled q.ask 0 xs ↔ xs = outcome q.kind q :=
  ⟨fun h => h.unique (dispatches q), fun h => h.symm ▸ dispatches q⟩

#print axioms traced_iff

end GlobalEffects
