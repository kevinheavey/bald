import DriverGatePair

/-! Controls at the actual FnMut cut. In particular, an Err after
unpacking must not be mistaken for a diagnostic Err. -/
namespace LinkReference.Equivalence.DriverGatePair
open DriverProductionObserve (Sites Prepared)
open DriverFinishGate (Resolver Ready sites execute)

variable {T : LinkRoutes.Types} {ε G P R D L O : Type}
  {r : Sites T ε G P R D L} {j : Work T ε P R D O}
  {b : Resolver T ε P R} {pop : P} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {p : Prepared c x us}

def trace (r : Sites T ε G P R D L) (j : Work T ε P R D O)
    (b : Resolver T ε P R) (pop : P) :=
  let n := sites r (leaves r j) b
  execute (inner n j) (leaves n j) pop

theorem early (h : Ready r (leaves r j) pop p) {e}
    (bad : b.resolve pop p.winners = .error e) :
    trace r j b pop = ([.callMut,.runResidual,.finishResidual],.error e) := by
  exact DriverFinishGate.nativeError h bad

theorem afterWrites (h : Ready r (leaves r j) pop p) {raw}
    (ok : b.resolve pop p.winners = .ok raw) :
    trace r j b pop =
      match r.diagnose pop (b.install pop (b.provides pop (b.bounds pop raw))) with
      | .error e => ([.callMut,.noMarking,.finishResidual],.error e)
      | .ok d => ([.callMut,.noMarking,.unpack],j.complete (j.pack d)) := by
  change execute (sites r (leaves r j) b) (leaves r j) pop = _
  rw [DriverFinishGate.reached (h.sitesReady b)]
  simp only [sites,h.winners,ok,DriverFinishGate.closure,DriverFinishGate.branch,
    DriverFinishGate.run,DriverFinishGate.outer,leaves]
  cases r.diagnose pop (b.install pop (b.provides pop (b.bounds pop raw))) <;> rfl

/-- Both errors can have the same payload. Diagnosing the raw result
would skip an actual call to complete in this case. -/
theorem wrongOperand (h : Ready r (leaves r j) pop p) {raw d e}
    (ok : b.resolve pop p.winners = .ok raw)
    (stale : r.diagnose pop raw = .error e)
    (fresh : r.diagnose pop (b.install pop (b.provides pop (b.bounds pop raw))) = .ok d)
    (late : j.complete (j.pack d) = .error e) :
    (trace r j b pop).2 = (r.diagnose pop raw).bind (joined r j).checked ∧
    (trace r j b pop).1 ≠ [.callMut,.noMarking,.finishResidual] := by
  rw [afterWrites h ok,fresh,stale]
  exact ⟨late,by intro eq; cases eq⟩

#print axioms early
#print axioms afterWrites
#print axioms wrongOperand
end LinkReference.Equivalence.DriverGatePair
