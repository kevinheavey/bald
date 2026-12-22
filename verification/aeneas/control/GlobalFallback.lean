import GlobalBranches
import GlobalFallbackGraph

/-! A fast request takes the direct path precisely for a defined,
direct-indexed, non-IFUNC section with an ordinary output placement.
A TLS record can fail after the direct assignment. A fallback
compacts the record exactly when the general call succeeds. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects.Fast
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def direct (q : Tests) :=
  q.kind == .section && q.answer (.value "move _14") && q.answer (.value "move _16") &&
    q.answer (.value "move _18") && q.answer (.variant "_21") && q.answer (.value "move _30")

def returned (q : Tests) : List Signal :=
  if q.answer (.value "move _90") then
    if q.answer (.variant "_93") then [.success] else [.error]
  else [.success]

def delegated (q : Tests) : List Signal :=
  [.delegate] ++ (if q.answer (.variant "_113") then [.compact,.success] else [.error])

def expected (q : Tests) :=
  if direct q then [.direct] ++ returned q else delegated q

private theorem directWrite : Delivers model 30 (fun q => [.direct] ++ returned q) := by
  have stop := finish model 81
  have ok := emit 62 [.success] stop
  have err := emit 44 [.error] stop
  exact emit 30 [.direct] (choose 38 (.value "move _90") (choose 41 (.variant "_93") ok err) ok)

private theorem general : Delivers model 70 delegated := by
  have stop := finish model 81
  have ok := emit 73 [.compact] (emit 74 [.success] stop)
  have err := emit 76 [.error] stop
  exact emit 70 [.delegate] (choose 72 (.variant "_113") ok err)

private theorem both (a b : Bool) (x y : List Signal) :
    (if a && b then x else y) = (if a then if b then x else y else y) := by
  cases a <;> rfl

private theorem sectionCase (q : Tests) (kind : q.kind = .section) :
    Trace model q.ask 3 (expected q) := by
  have placed := choose 13 (.value "move _30") directWrite general
  have found := choose 10 (.variant "_21") placed general
  have plain := choose 6 (.value "move _18") found general
  have small := choose 4 (.value "move _16") plain general
  have defined := choose 3 (.value "move _14") small general
  simpa only [expected,direct,kind,beq_self_eq_true,Bool.true_and,both] using defined q

theorem dispatch (q : Tests) : Trace actual q.ask 0 (expected q) := by
  apply (equivalent q _).mpr
  let e := Exit.switch (.variant "(*_4).2") [(Kind.section.name,3)] (some 70)
  have firstStep : model 0 = some ([],e) := rfl
  by_cases eq : q.kind = .section
  · have step : successor q.ask e = some 3 := by
      change ([(Kind.section.name,3)].lookup q.kind.name).or (some 70) = _
      rw [eq]
      rfl
    exact .step firstStep step (sectionCase q eq)
  · have step : successor q.ask e = some 70 := by
      change ([(Kind.section.name,3)].lookup q.kind.name).or (some 70) = _
      cases hk : q.kind <;> first | rfl | contradiction
    have fallback : expected q = delegated q := by simp [expected,direct,eq]
    rw [fallback]
    exact Trace.step (events := []) firstStep step (general q)

theorem traced_iff (q : Tests) (xs : List Signal) :
    Trace actual q.ask 0 xs ↔ xs = expected q :=
  ⟨fun h => h.unique (dispatch q), fun h => h.symm ▸ dispatch q⟩

#print axioms traced_iff

end GlobalEffects.Fast
