import DriverScopeJoinSites

/-! Negative controls at the actual carrier types, independent of any
test driver, diagnostic string or chosen layout. -/
namespace LinkReference.Equivalence.DriverScopeJoin.Controls
open CoreLink (Files)
open DriverProductionObserve (Native)
open DriverProductionRoot (Front calls)
open DriverFreshExits (argv)
open DriverScopeDisk (overlay overlayReads)
open DriverUnifiedScope (InputKind)
set_option maxRecDepth 16384

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : Front T} {t : LinkRoutes.Calls T} {fs : Files}
  (e : Execution u f t fs)

/-- Independent witnesses cannot change which native population is
being certified on one disk. -/
theorem unique (other : Execution u f t fs) : e.g = other.g ∧ e.pop = other.pop := by
  have group := Except.ok.inj (e.entry.opened.symm.trans other.entry.opened)
  have load : r.load e.g = .ok e.pop := e.entry.loaded
  rw [group] at load
  exact ⟨group,Except.ok.inj (load.symm.trans other.entry.loaded)⟩

/-- A failure from checked would otherwise look like either refusal
after erasing the error at the Linker boundary. -/
theorem late {a d err} (bound : r.bind e.pop = .ok a) (diag : r.diagnose e.pop a = .ok d)
    (fail : r.checked d = .error err) :
    u.link fs argv = none ∧ Execution.check f t fs = some (some ()) ∧ ¬e.Local .caller := by
  have run : u.run fs argv = .error err := by
    rw [e.run,bound]
    change (r.diagnose e.pop a).bind r.checked = _
    rw [diag]; exact fail
  refine ⟨congrArg Except.toOption run,?_,?_⟩
  · rw [e.check_eq,bound]
    change some ((r.diagnose e.pop a).toOption.map fun _ => ()) = _
    rw [diag]; rfl
  · rintro ⟨x,y,hx,hy,o,_⟩
    have clash := (e.image hx hy o).1.symm.trans run
    cases clash

/-- Returning the right external failure at the wrong site cannot
satisfy the gate proof for the renamed use. -/
theorem early {err} (fail : r.bind e.pop = .error err) :
    u.link fs argv = none ∧ ¬e.Local .renamed := by
  have run : u.run fs argv = .error err := by rw [e.run,fail]; rfl
  refine ⟨congrArg Except.toOption run,?_⟩
  rintro ⟨b,bound,_⟩
  have eq := e.gates.bind.symm.trans bound
  rw [fail] at eq
  cases eq

include e in
/-- Even changing an existing output to arbitrary bytes has no effect
on the sequential image or on which of the two gates fails. -/
theorem replace (k : InputKind) (b : ByteArray) (read : DriverScopeDisk.Reads fs k)
    (cmd : f.command fs argv = f.command (overlay {read := fun _ => some b} k) argv) :
    let d := overlay {read := fun _ => some b} k
    d.read "out" = some b ∧ Execution.check f t fs = Execution.check f t d ∧
    LinkRoutes.Stage.link (calls f t) fs argv = LinkRoutes.Stage.link (calls f t) d argv :=
  ⟨rfl,e.transport read (overlayReads _ k) cmd⟩

#print axioms unique
#print axioms late
#print axioms early
#print axioms DriverScopeJoin.Controls.replace
end LinkReference.Equivalence.DriverScopeJoin.Controls
