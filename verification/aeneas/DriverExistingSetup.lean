import DriverSetupEntry
import DriverEntryExisting

/-! Stripped GNU two-file link_full, one foreground worker. Retain the
command, stable regular-file metadata and normal library/drop contracts
of DriverDriveSetup. Use the rustc MIR replay on existing metadata and
the source projection of start_stripped after its scheduled edge. Effects
may depend on the entire disk and the transaction's staging object.

The old control projection only walks bb23 (four workers) and the
residual after a scheduled call. Characterize its domain before extending
it at the same prep site. No statement here about later reuse or commit. -/
namespace LinkReference.Equivalence.DriverExistingSetup
open CoreLink (Files)
open DriverEntryExisting (Effects before readyIO threshold)
open DriverDriveSetup (Output prepopulate erase)
open DriverDriveSites (Aux prep passed)
open DriverFreshExits (argv)
open DriverProductionObserve (paths)
open DriverSetupEntry (View)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {ε H X Stage G C E U : Type}

/-- Reify the IO boundary of start_stripped, retaining all call operands. -/
structure IOAt (ε H X Stage : Type) where
  staging : X → Stage
  effects : Files → Stage → String → DriverEntryExisting.Request → Bool → Bool → Effects ε H

variable (io : IOAt ε H X Stage) (tx : X) (estimate : Option UInt64)

def output (d : Files) : Output ε H X Stage :=
  ⟨io.staging, fun stage path span workers tmp compares =>
    DriverEntryExisting.start (io.effects d stage path ⟨span,workers⟩ tmp compares)⟩

def atDisk (d : Files) (q : DriverEntryExisting.Request) :=
  io.effects d (io.staging tx) "out" q false true

private theorem schedules (n : Nat) :
    DriverDriveSetup.scheduled paths.length n true =
      (decide (threshold ≤ n) && decide (min n (8 <<< 30) < 512 <<< 20)) := by
  unfold DriverDriveSetup.scheduled
  dsimp only
  unfold threshold
  cases decide (32 <<< 20 ≤ n) <;> cases decide (min n (8 <<< 30) < 512 <<< 20) <;>
    decide +kernel

attribute [local irreducible] DriverDriveSetup.layout DriverDriveSetup.caller
  DriverDriveSetup.immediate DriverDriveSetup.scheduled DriverDriveSetup.residualRows

/-- Exact old support on a present output. In particular an observed
Ok(None) is different from the outer None of this partial interpreter. -/
theorem previous (d : Files) (n : Nat) (result : Except ε (Option H)) :
    prepopulate (output io d) tx false estimate (some n) = some result ↔
      threshold ≤ n ∧ n < 512 <<< 20 ∧
      ∃ e, DriverEntryExisting.start (atDisk io tx d ⟨(n,n),4⟩) = .error e ∧
        result = .error e := by
  rw [DriverDriveSetup.preResult,DriverDriveSetup.layout,DriverDriveSetup.immediateOK,
    schedules]
  have cap : (512 <<< 20 : Nat) ≤ 8 <<< 30 := by decide
  by_cases lo : threshold ≤ n
  · by_cases hi : n < 512 <<< 20
    · have lt := Nat.lt_of_lt_of_le hi cap
      simp only [lo,hi,Nat.min_eq_left (Nat.le_of_lt lt),decide_true,Bool.true_and,beq_self_eq_true,
        ite_true,DriverDriveSetup.residualOK, true_and,output,atDisk]
      cases DriverEntryExisting.start (io.effects d (io.staging tx) "out" ⟨(n,n),4⟩ false true)
        <;> simp [eq_comm]
    · have h : ¬ min n (8 <<< 30) < 512 <<< 20 := by omega
      simp only [h,hi,decide_false,Bool.and_false]
      simp
  · simp [lo]

variable (mode : Bool)

def layout (d : Files) :=
  match d.read "out" with
  | none => DriverDriveSetup.layout (output io d) tx 1 estimate none
  | some old => DriverEntryExisting.Mir.replay (atDisk io tx d) mode old.size

def prepare (d : Files) :=
  if DriverDriveSetup.caller then
    (prep false).execute (fun pc s => match pc with
      | 22 => layout io tx estimate mode d
      | 23 => some s
      | _ => none) passed (.ok none)
  else none

theorem prepared (d : Files) :
    prepare io tx estimate mode d = some (before (atDisk io tx d) d) := by
  rw [prepare,DriverDriveSetup.callerOK,DriverDriveSites.prepFlow]
  simp only [ite_true,DriverDriveSites.Flow.execute]
  have h : layout io tx estimate mode d = some (before (atDisk io tx d) d) := by
    unfold layout
    cases present : d.read "out" with
    | none =>
      rw [← DriverDriveSetup.preResult _ _ false, DriverDriveSetup.fresh, before,present]
      rfl
    | some old => exact DriverEntryExisting.existing _ mode present
  rw [h]
  rfl

theorem extendsPrevious (d : Files) {result : Except ε (Option H)}
    (supported : prepopulate (output io d) tx false estimate
      ((d.read "out").map ByteArray.size) = some result) :
    prepare io tx estimate mode d = some result := by
  rw [prepared,before]
  cases present : d.read "out" with
  | none =>
    rw [present,Option.map_none,DriverDriveSetup.fresh] at supported
    exact supported
  | some old =>
    rw [present,Option.map_some,previous] at supported
    obtain ⟨lo,hi,e,err,rfl⟩ := supported
    have lt : old.size < 8 <<< 30 := by
      exact Nat.lt_of_lt_of_le hi (by decide)
    rw [DriverEntryExisting.setup,Option.map_some,Option.bind_some,DriverEntryExisting.scheduled lo,
      ite_eq_left hi,
      Nat.min_eq_left (Nat.le_of_lt lt)]
    exact congrArg some err

variable (s : Aux ε G) (v : G → View C E U H X)

/-- Only extend at present metadata and the specified command. Keep
the same transaction and return payload for the implicit site. -/
def aux (d : Files) : Aux ε G :=
  let installed : Aux ε G :=
    { s with setup := fun disk args =>
        if args = argv then
          ((prepare io tx estimate mode disk).map erase).getD (s.setup disk args)
        else s.setup disk args }
  match prepare io tx estimate mode d with
  | some (.ok h) => DriverDriveImplicit.install installed (DriverSetupEntry.frame tx h v)
  | _ => installed

/-- At the disk used by project, both leaves agree with the original
installation whenever it supplies a result. -/
theorem compatible (d : Files) {result : Except ε (Option H)}
    (supported : prepopulate (output io d) tx false estimate
      ((d.read "out").map ByteArray.size) = some result) :
    let old := DriverSetupEntry.aux (output io d) tx estimate s v d
    let new := aux io tx estimate mode s v d
    new.setup d = old.setup d ∧ new.implicitArgs = old.implicitArgs ∧ new.member = old.member := by
  simp only [aux,DriverSetupEntry.aux,extendsPrevious io tx estimate mode d supported,supported]
  cases result <;> refine ⟨?_,rfl,rfl⟩ <;> funext args <;>
    simp only [DriverDriveImplicit.install,DriverDriveSetup.install,supported,
      extendsPrevious io tx estimate mode d supported]

def Safe (d : Files) : Prop :=
  ∀ old, d.read "out" = some old → threshold ≤ old.size →
    readyIO (atDisk io tx d ⟨(min old.size (8 <<< 30),min old.size (8 <<< 30)),
      if old.size < 512 <<< 20 then 4 else 16⟩)

theorem setup (d : Files) :
    (aux io tx estimate mode s v d).setup d argv = erase (before (atDisk io tx d) d) := by
  rw [aux,prepared]
  cases h : before (atDisk io tx d) d <;>
    simp only [DriverDriveImplicit.install,prepared,h,ite_true,Option.map_some,Option.getD_some]

theorem reaches (d : Files) :
    (aux io tx estimate mode s v d).setup d argv = .ok () ↔ Safe io tx d := by
  rw [setup,Safe,← DriverEntryExisting.before_iff]
  cases before (atDisk io tx d) d <;> simp [erase]

theorem beforeMember {d : Files} {h : Option H} {g : G}
    (ok : before (atDisk io tx d) d = .ok h) (fresh : DriverDriveImplicit.Fresh (v g)) :
    DriverDriveImplicit.original (DriverSetupEntry.frame tx h v g) =
      some (DriverSetupEntry.frame tx h v g, ((v g).common,(v g).elf), (v g).units, (v g).cachePath) ∧
    (aux io tx estimate mode s v d).implicitArgs g = .ok () ∧
    (aux io tx estimate mode s v d).member = s.member := by
  have f : DriverDriveImplicit.Fresh (DriverSetupEntry.frame tx h v g) := fresh
  rw [aux,prepared,ok]
  exact ⟨DriverDriveImplicit.originalArgs _ f,DriverDriveImplicit.implicitArgs _ (DriverSetupEntry.frame tx h v) g f,rfl⟩

#print axioms previous
#print axioms prepared
#print axioms extendsPrevious
#print axioms compatible
#print axioms reaches
#print axioms beforeMember
end LinkReference.Equivalence.DriverExistingSetup
