import RuntimeWiring
import RuntimeAccess

/-! Carry the final switch values through the interface and link checks
and into the backend. Preserve the distinction between the two failure
phases, including the exact rejected requests. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link runtime
open Wasm.Kind Wasm.Kind.Link
namespace Wasm.Runtime

inductive Outcome where
  | interface (err : InterfaceConflicts)
  | failed (err : link.Errors)
  | accepted (opts : Options)

def finish (o : Options) (xs : List Flag) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (z p : Bool) (t : Overrides) : Result Outcome := do
  let first ← kind.init
  let q ← run xs first
  let pair ← runtime_initial
  let result ← connection q pair.1 pair.2 f
  match result with
  | .Err err => ok (.interface err)
  | .Ok ready => do
    let input ← runtime_link ready g s z
    let decision ← prepare input q ready.table
    match decision with
    | .Err err => ok (.failed err)
    | .Ok valid => do
      let out ← runtime_install o ready valid p t
      ok (.accepted out)

def conflict (f : ThreadRequests) := f.shared_memory && f.cooperative

theorem progress (o : Options) (xs : List Flag) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (z p : Bool) (t : Overrides) :
    let q := state xs empty
    finish o xs f g s z p t = ok
      (if conflict f then .interface ⟨none,false,true⟩
       else if invalid q f g s z then .failed ⟨inputs f g s z,q,false⟩
       else .accepted (installed o f q g s z p t)) := by
  dsimp only
  simp only [finish,start,history,initial,bind_ok]
  generalize state xs empty = q
  have ready : connection q ⟨none,none⟩ ⟨false,false,false⟩ f =
      ok (if conflict f then .Err ⟨none,false,true⟩ else .Ok (prepared q f)) :=
    connected q f
  rw [ready,bind_ok]
  cases a : conflict f
  · have tab : (prepared q f).table = tableFor q f := rfl
    simp only [Bool.false_eq_true,↓reduceIte,configure,bind_ok,tab,gate]
    cases b : invalid q f g s z <;> simp [assign]
  · simp

theorem recovered (o : Options) (f : ThreadRequests) (q : Requests) (g : Option Bool)
    (s : Strip) (z p : Bool) (t : Overrides) (agree : conflict f = false) (legal : invalid q f g s z = false) :
    outputFlags (installed o f q g s z p t) = q ∧ thread (installed o f q g s z p t) = f := by
  have good : badKind q = false := by
    simp only [invalid,Bool.or_eq_false_iff] at legal
    exact legal.1.1
  refine ⟨(requested q).2.1 good,?_⟩
  obtain ⟨sh,co⟩ := f
  cases sh <;> cases co <;> first | rfl | contradiction

#print axioms progress
#print axioms recovered
end Wasm.Runtime
