import DriverDiskCommandNative

/-! Boundary checks for the command and the native projection. -/
namespace LinkReference.Equivalence.DriverDiskCommand.Controls
open CoreLink (Files)
open DriverProductionObserve (Native paths)
open DriverProductionRoot (Front Inputs calls)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads overlay overlayReads)
open DriverScopeJoin (Caller Execution)
open DriverUnifiedScope (InputKind)
open DriverRouteEvidence.Witness (j1 src o1)
set_option maxRecDepth 16384

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {fs : Files} {k : InputKind} {t : LinkRoutes.Calls T}
  (settings : Context → T.Settings) (f : Front T)

/-- A search result or archive directive cannot be
silently flattened into the direct path list. -/
theorem reject (p : String) :
    direct (.file p {searched := true}) = none ∧
    direct (.file p {whole := true}) = none ∧
    direct (.group [.file p {}]) = none ∧ direct (.lib [.file p {}]) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- A disk that violates the path component of CommandFiles.Fits.
Even the canonical names of the two inputs are arbitrary. -/
theorem outside (kind : InputKind) (bytes : ByteArray) (name : String → String) :
    let d := overlay {read := fun _ => some bytes,canonical := name} kind
    d.read "out" = some bytes ∧ d.canonical = name ∧
    ¬(∀ p b, d.read p = some b → p.utf8ByteSize ≤ 4096) ∧
    (front settings f).command d argv = some (settings (j1,src,o1),paths) := by
  refine ⟨rfl,rfl,?_,command settings f (overlayReads _ kind)⟩
  intro bound
  let p := String.ofList (List.replicate 4097 'x')
  have long : 4096 < p.utf8ByteSize := by decide +kernel
  have ha : p ≠ "a.o" := by intro eq; rw [eq] at long; revert long; decide
  have hb : p ≠ "b.o" := by intro eq; rw [eq] at long; revert long; decide
  exact Nat.not_le.mpr long (bound p bytes (by simp [overlay,ha,hb]))

/-- Change every other read without supplying command equality. -/
theorem unrelated (a : Reads fs k) (base : Files)
    (e : Execution u (front settings f) t fs) :
    let c := front settings f
    Execution.check c t fs = Execution.check c t (overlay base k) ∧
    LinkRoutes.Stage.link (calls c t) fs argv = LinkRoutes.Stage.link (calls c t) (overlay base k) argv :=
  transport settings f a (overlayReads base k) e

/-- The shared context cannot disguise a failure at the second worker.
A successful parse of the first operand is unnecessary. -/
theorem secondFailed (a : Reads fs k) (raw : G → Inputs T.Object)
    (w : Workers settings f raw r fs)
    (bad : f.eager (settings (j1,src,o1)) 1 "b.o" LinkShared.second = none)
    (tail : LinkRoutes.Calls T) :
    (DriverCallerSelection.projected r raw f).command fs argv = none := by
  have fail := (DriverProductionRoot.failed tail (command settings f a)
    (i := 1) (by decide) (by
      intro b read
      cases Option.some.inj (read.symm.trans a.readB)
      exact bad)).1
  have none_ := (observe settings f raw a w).trans fail
  cases h : r.expand fs argv with
  | error => simp [DriverCallerSelection.projected,h,Except.toOption]
  | ok g => rw [h] at none_; cases none_

#print axioms reject
#print axioms outside
#print axioms unrelated
#print axioms secondFailed
end LinkReference.Equivalence.DriverDiskCommand.Controls
