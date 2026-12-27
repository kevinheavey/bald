import DriverDriveSetupPaths
import DriverUnifiedScope

/-! Specialization at DriverFreshExits.argv, with paths as regular File
inputs, Executable, GC/ICF/incremental/stats off and strip_all on.
These are command projections, not a parser proof. Use the ordinary
snapshot contract on out (missing means symlink_metadata fails, present
means regular, readable and stable). A dangling symlink or concurrent
replacement needs a different contract. All non-Result calls, collection
of search directories, inspection and drops return normally. -/
namespace LinkReference.Equivalence.DriverDriveSetup
open DriverProductionObserve (paths Native)
open DriverDriveSites (Aux prep passed setupRun project leaves)
open DriverFreshExits (argv)
open CoreLink (Files)
open Control_bald_elf_memory

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {ε H Tx Stage G P R D L : Type} {T : LinkRoutes.Types}

/-- Opaque output IO. Neither operation is required on the fresh path. -/
structure Output (ε H Tx Stage : Type) where
  staging : Tx → Stage
  startStripped : Stage → String → Nat × Nat → Nat → Bool → Bool → Except ε (Option H)

/-- Decode the two constructors and the transfer of the payload at
bb185. The corresponding type and named variant checks are in small. -/
def readReturn (t : Aeneas.Control.Data.Table) : Option (Except ε (Option H)) := do
  let some [⟨src, .construct _ (some 0) []⟩,
            ⟨"_0", .construct _ (some 0) [.move arg .other]⟩] := t.row? 185 | none
  guard (src == arg)
  return .ok none

theorem decoded : readReturn data_fn_start = some (Except.ok (ε := ε) (none : Option H)) := by
  rfl

variable (io : Output ε H Tx Stage) (tx : Tx)

/-- Reached paths of start_layout_prepopulate. bb71 short-circuits
before the estimate test, independently of _4 (estimate.bytes).
Primed sizes and collected dirs are forwarded but never queried. The
outer None also covers unsupported successful existing-output starts. -/
def layout (workers : Nat) (_estimate : Option UInt64) (metadata : Option Nat) :
    Option (Except ε (Option H)) :=
  if workers == 1 && immediate paths.length then
    match metadata with
    | none => if absent then readReturn data_fn_start else none
    | some size =>
      if scheduled paths.length size true then
        let len := min size (8 <<< 30)
        match io.startStripped (io.staging tx) "out" (len,len) 4 false true with
        | .ok _ => none
        | .error e => if residualRows fn_start data_fn_start then some (.error e) else none
      else none
  else none

/-- Execute the two actual driver sites before erasing the layout
payload. Result::inspect visits its closure only for Ok. The stats-off
closure is certified with the absent path. -/
def prepopulate (debug : Bool) (estimate : Option UInt64) (metadata : Option Nat) :=
  if caller then
    (prep debug).execute (fun pc s => match pc with
      | 22 => layout io tx 1 estimate metadata
      | 23 => some s
      | _ => none) passed (.ok none)
  else none

variable (debug : Bool) (estimate : Option UInt64)
attribute [local irreducible] layout prepopulate caller immediate absent scheduled residualRows DriverDriveSites.callFull

theorem preResult (metadata : Option Nat) :
    prepopulate io tx debug estimate metadata = layout io tx 1 estimate metadata := by
  rw [prepopulate,callerOK,DriverDriveSites.prepFlow]
  simp only [ite_true,DriverDriveSites.Flow.execute]
  cases layout io tx 1 estimate metadata <;> rfl

theorem fresh :
    prepopulate io tx debug estimate none = some (.ok none) := by
  rw [preResult,layout,immediateOK,absentOK,decoded]
  rfl

def advice := 32 <<< 20

theorem existing (e : ε)
    (err : io.startStripped (io.staging tx) "out" (advice,advice) 4 false true = .error e) :
    prepopulate io tx debug estimate (some advice) = some (.error e) := by
  rw [preResult,layout,immediateOK]
  have h : scheduled paths.length advice true = true := scheduledOK
  simp only [Bool.true_and, beq_self_eq_true, ite_true, h, residualOK]
  change (match io.startStripped (io.staging tx) "out" (advice,advice) 4 false true with
          | .ok _ => none
          | .error a => some (Except.error (α := Option H) a)) = _
  rw [err]

def erase : Except ε (Option H) → Except ε Unit
  | .ok _ => .ok ()
  | .error e => .error e

/-- Agreement with the existing setup action on every supported result. -/
theorem eraseResult (metadata : Option Nat) :
    (prepopulate io tx debug estimate metadata).map erase =
      (layout io tx 1 estimate metadata).bind fun v => setupRun debug (erase v) := by
  rw [preResult]
  cases layout io tx 1 estimate metadata with
  | none => rfl
  | some v =>
    change some (erase v) = setupRun debug (erase v)
    rw [DriverDriveSites.setupReturn,DriverDriveSites.startReturn]

variable (s : Aux ε G) (fs : Files)

/-- Replace only setup at the exact words. Unsupported paths keep the
old observation. Neither theorem below needs any equation for it. -/
def install : Aux ε G :=
  { s with setup := fun disk args =>
    if args = argv then
      ((prepopulate io tx debug estimate ((disk.read "out").map ByteArray.size)).map erase).getD (s.setup disk args)
    else s.setup disk args }

theorem ready (missing : fs.read "out" = none) :
    (install io tx debug estimate s).setup fs argv = .ok () := by
  simp only [install, ite_true, missing, Option.map_none, fresh]
  rfl

theorem directReady (scope : DriverUnifiedScope.Scope fs argv) :
    (install io tx debug estimate s).setup fs argv = .ok () := by
  apply ready
  obtain ⟨_,a,_,rfl⟩ := scope
  rfl

theorem callerReady :
    (install io tx debug estimate s).setup (DriverUnifiedScope.snapshot .caller) argv = .ok () :=
  directReady io tx debug estimate s _ (DriverUnifiedScope.inhabited .caller)

variable (r : Native T ε G P R D L)

theorem run (scope : DriverUnifiedScope.Scope fs argv)
    (direct : ∀ g, r.expand fs argv = .ok g → s.implicitArgs g = .ok () ∧ s.member g = .ok g) :
    (project r (install io tx debug estimate s) fs).run fs argv =
      (r.expand fs argv).bind (project r (install io tx debug estimate s) fs).expanded :=
  DriverDriveSites.run r _ fs (directReady io tx debug estimate s fs scope) direct

theorem stop (prior : ((fs.read "out").map ByteArray.size) = some advice) (e : ε)
    (err : io.startStripped (io.staging tx) "out" (advice,advice) 4 false true = .error e) :
    (project r (install io tx debug estimate s) fs).run fs argv = .error e := by
  have failed : (leaves r (install io tx debug estimate s) fs argv).setup = .error e := by
    simp only [leaves, install, ite_true, prior, existing io tx debug estimate e err]
    rfl
  change DriverDriveSites.linkFull (leaves r (install io tx debug estimate s) fs argv) = _
  apply Option.some.inj
  unfold DriverDriveSites.linkFull
  rw [Option.some_get,DriverDriveSites.fullResult,failed]
  rfl

#print axioms decoded
#print axioms preResult
#print axioms fresh
#print axioms existing
#print axioms eraseResult
#print axioms ready
#print axioms directReady
#print axioms callerReady
#print axioms run
#print axioms stop
end LinkReference.Equivalence.DriverDriveSetup
