import DriverFinishGateRoute

/-! Negative controls distinguish equal payloads at different call sites.
An implementation testing only the final Except cannot tell these apart. -/
namespace LinkReference.Equivalence.DriverFinishGate
open DriverProductionObserve (Sites Prepared)
variable {T : LinkRoutes.Types} {ε G P R D L O : Type} {r : Sites T ε G P R D L}
  {l : Leaves T ε P R O} {pop : P} {c : LinkRoutes.Calls T} {x : T.Settings}
  {us : List T.Object} {p : Prepared c x us}

theorem precedence {e other : ε} (start : l.before pop = .ok ())
    (drops : r.comdat pop = .error e) (shards : r.globals pop = .error other) :
    execute r l pop = ([],.error e) := by
  unfold execute
  rw [start,drops,shards]
  rfl

/-- A successful classify_all alone is insufficient if preparing the
pre-layout failed. The error exits run before call_mut. -/
theorem preLayout {d s pre e} (start : l.before pop = .ok ())
    (drops : r.comdat pop = .ok d) (shards : r.globals pop = .ok s)
    (opts : l.options pop d s = .ok ()) (classes : r.classify pop = .ok pre)
    (bad : l.preCore pop pre = .error e) :
    execute r l pop = ([.finishResidual],.error e) := by
  unfold execute
  rw [start,drops,shards,classes]
  simp only [branch,opts,bad]

theorem earlier {e other : ε} (different : e ≠ other)
    (bad : l.before pop = .error e) (bind : r.bind pop = .error other) :
    (project r l).finish pop ≠ (r.bind pop).bind (r.bound pop) := by
  simp [project,execute,branch,bad,bind,Except.bind,different]

theorem late {a : R} {e : ε} (h : Ready r l pop p) (ok : r.bind pop = .ok a)
    (failed : (l.tail pop p.winners p.classes).resume a = .error e) :
    execute r l pop = ([.callMut,.noMarking,.finishResidual],.error e) := by
  rw [reached h,ok]
  simp only [outer,run,branch,failed]
  rfl

theorem unpacked {a : R} {o : O} (h : Ready r l pop p) (ok : r.bind pop = .ok a)
    (returned : (l.tail pop p.winners p.classes).resume a = .ok o) :
    execute r l pop =
      ([.callMut,.noMarking,.unpack],(l.tail pop p.winners p.classes).complete o) := by
  rw [reached h,ok]
  simp only [outer,run,branch,returned]
  rfl

theorem wrongResolution :
    let k : Tail Nat Nat Nat := ⟨fun a => .ok a, fun o => .error o⟩
    let b := closure (.ok 3) (· + 1) (· * 2) (· + 5)
    (outer k (run b k)).2 = .error 13 ∧
    (outer k (run b k)).2 ≠ (outer k (run (.ok 3) k)).2 := by
  exact ⟨rfl,by intro h; cases h⟩

#print axioms precedence
#print axioms preLayout
#print axioms earlier
#print axioms late
#print axioms unpacked
#print axioms wrongResolution
end LinkReference.Equivalence.DriverFinishGate
