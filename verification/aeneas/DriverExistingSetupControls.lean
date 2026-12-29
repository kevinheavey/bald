import DriverExistingSetupClaim

/-! Counterexamples in the IO observation model. A handle metadata error
can stop this caller even on the exact two input reads. This does not
assert that a particular filesystem will produce the error. -/
namespace LinkReference.Equivalence.DriverExistingSetup.Controls
open CoreLink (Files)
open DriverEntryExisting (before threshold Effects File)
open DriverFreshExits (argv)
open DriverProductionObserve (Native Entry)
open DriverScopeDisk (Reads overlay overlayReads)
open DriverUnifiedScope (InputKind)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def reuse : Effects Nat File where
  embedded := false
  sparse := false
  working := true
  reserved := false
  reservationHeld := false
  reusable := true
  opened := true
  mayOverwrite := true
  renamed := true
  created := true
  guard := fun _ => .ok ()
  stat := fun _ => .ok ()
  mapping := some

def failed := {reuse with stat := fun | .reused => .error 7 | _ => .ok ()}

def constant (x : Effects Nat File) : IOAt Nat File Nat Nat :=
  ⟨Nat.succ,fun _ _ _ _ _ _ => x⟩

def old (n : Nat) : ByteArray := ⟨Array.replicate n 165⟩

theorem size (n : Nat) : (old n).size = n := Array.size_replicate ..

def disk (k : InputKind) (n : Nat) :=
  overlay {read := fun p => if p = "out" then some (old n) else none} k

theorem read (k : InputKind) (n : Nat) : Reads (disk k n) k := overlayReads _ k

theorem present (k : InputKind) (n : Nat) : (disk k n).read "out" = some (old n) := rfl

def base : DriverDriveSites.Aux Nat Unit :=
  ⟨fun _ _ => .error 1,fun _ => .error 2,Except.ok,fun _ => true,fun _ => 3⟩

def view (_ : Unit) : DriverSetupEntry.View Nat Nat String File Nat :=
  ⟨7,8,none,none,[],[0,1],["a.o","b.o"],1024,some .reserved,99,some "cache"⟩

/-- Exact uniform guarantee, with no condition on any IO observation.
Quantify over one concrete family of result types already rich enough
to separate all sizes. This holds even outside Reads. -/
theorem guaranteed (mode : Bool) (d : Files) :
    (∀ io : IOAt Nat File Nat Nat, (aux io 7 none mode base view d).setup d argv = .ok ()) ↔
      ∀ bytes, d.read "out" = some bytes → bytes.size < threshold := by
  constructor
  · intro all bytes found
    apply Nat.lt_of_not_ge
    intro h
    have ok := (reaches _ _ _ _ _ _ _).mp (all (constant failed))
    have bad := ok bytes found h
    exact (by simp [DriverEntryExisting.readyIO,failed,reuse] : ¬ DriverEntryExisting.readyIO failed) bad
  · intro small io
    apply (reaches _ _ _ _ _ _ _).mpr
    intro bytes found large
    exact False.elim (Nat.not_lt_of_ge large (small bytes found))

/-- Observe every call operand on the large-worker path. The other
outcomes deliberately differ from both the expected handle and fallback. -/
def wide : IOAt Nat File Nat Nat :=
  ⟨Nat.succ,fun _ stage path q tmp compares =>
    if stage == 8 && path == "out" && q == ⟨(8 <<< 30,8 <<< 30),16⟩ &&
        !tmp && compares then reuse else failed⟩

theorem capped (mode : Bool) (k : InputKind) :
    let d := disk k ((8 <<< 30) + 1)
    prepare wide 7 none mode d = some (.ok (some .reused)) ∧
    (aux wide 7 none mode base view d).implicitArgs () = .ok () := by
  intro d
  have ok : before (atDisk wide 7 d) d = .ok (some .reused) := by
    unfold d before
    rw [present,Option.map_some,size]
    rfl
  exact ⟨(prepared _ _ _ _ _).trans (congrArg some ok),
    (beforeMember wide 7 none mode base view ok (g := ()) ⟨rfl,rfl,rfl⟩).2.1⟩

/-- Same incoming leaves, same one-byte output. The old interpreter
delegates and fails. The extended one reaches both argument sites. -/
theorem oneByte (mode : Bool) (k : InputKind) :
    let d := disk k 1
    let io := constant failed
    (DriverSetupEntry.aux (output io d) 7 none base view d).setup d argv = .error 1 ∧
    (aux io 7 none mode base view d).setup d argv = .ok () ∧
    (aux io 7 none mode base view d).implicitArgs () = .ok () := by
  intro d io
  have unsupported : DriverDriveSetup.prepopulate (output io d) 7 false none
      ((d.read "out").map ByteArray.size) = none := by
    rw [show d.read "out" = some (old 1) from present k 1,Option.map_some,size]
    cases h : DriverDriveSetup.prepopulate (output io d) 7 false none (some 1) with
    | none => rfl
    | some result =>
      exact False.elim ((by decide : ¬ threshold ≤ 1) ((previous io 7 none d 1 result).mp h).1)
  have ok : before (atDisk io 7 d) d = .ok none :=
    DriverEntryExisting.prior _ (present k 1) (by rw [size]; decide)
  refine ⟨?_,?_,(beforeMember io 7 none mode base view ok (g := ()) ⟨rfl,rfl,rfl⟩).2.1⟩
  · simp only [DriverSetupEntry.aux,unsupported,DriverDriveSetup.install,ite_true]
    rfl
  · rw [setup,ok]; rfl

private def types : LinkRoutes.Types :=
  ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
    Unit,Unit,Unit,Unit,Unit⟩

/-- A concrete continuation that can return a byte or a diagnostic.
Every downstream operation beyond finish is unused. -/
private def native (answer : Except Nat ByteArray) : Native types Nat Unit Unit Unit Unit Unit where
  run _ _ := .error 4
  expand _ _ := .ok ()
  expanded _ := .error 5
  load _ := .ok ()
  finish _ := answer
  bind _ := .error 6
  binding _ := ()
  bound _ _ := .error 6
  diagnose _ _ := .error 6
  checked _ := .error 6
  layout _ := .error 6
  emit _ := .error 6
  buffer _ := .error 6
  fresh _ := .error 6
  content _ _ := .error 6
  tables _ _ := .error 6
  headers _ _ := .error 6
  frames _ := ()
  addresses _ := ()
  settings _ := ()
  objects _ := []
  globals _ := .error 6
  comdat _ := .error 6
  winners _ := ()
  classify _ := .error 6
  kept _ _ _ := false
  postBinding _ := ()
  postObjects _ := []

private def test (mode : Bool) (x : Effects Nat File) (answer : Except Nat ByteArray) :=
  caller (constant x) 7 none mode base view none id toString (native answer)

private def enters (mode : Bool) (x : Effects Nat File) (answer : Except Nat ByteArray) (d : Files) :=
  let u := test mode x answer
  Entry {native answer with run := u.run, expanded := u.expanded d} d argv () ()

private theorem atLimit (k : InputKind) (x : Effects Nat File) :
    before (atDisk (constant x) 7 (disk k threshold)) (disk k threshold) =
      DriverEntryExisting.start x := by
  rw [before,present,Option.map_some,size]
  rfl

/-- Vary only the reused handle stat. A different error also separates
the paths, whereas equal errors mask the stop in Entry.result. -/
theorem counterexample (mode : Bool) (k : InputKind) :
    let d := disk k threshold
    let bytes : ByteArray := ⟨#[42]⟩
    Reads d k ∧ d.read "out" = some (old threshold) ∧
    (test mode failed (.ok bytes)).run d argv = .error 7 ∧
    ¬ enters mode failed (.ok bytes) d ∧
    ¬ enters mode failed (.error 8) d ∧
    enters mode failed (.error 7) d ∧
    enters mode reuse (.ok bytes) d ∧
    (test mode reuse (.ok bytes)).run d argv = .ok bytes := by
  intro d bytes
  have fail : before (atDisk (constant failed) 7 d) d = .error 7 := atLimit k failed
  have halted (a : Except Nat ByteArray) : (test mode failed a).run d argv = .error 7 :=
    stop _ _ _ _ _ _ _ _ _ _ fail
  have good : enters mode reuse (.ok bytes) d :=
    entry _ _ _ _ _ _ _ _ _ _ (read k threshold) rfl ⟨rfl,rfl,rfl⟩ rfl rfl
      ((DriverEntryExisting.before_iff _).mp ⟨some .reused,atLimit k reuse⟩)
  refine ⟨read k threshold,present k threshold,halted _,?_,?_,?_,good,Entry.result good⟩
  · intro h
    have impossible : Except.error 7 = (Except.ok bytes : Except Nat ByteArray) :=
      (halted _).symm.trans (Entry.result h)
    cases impossible
  · intro h
    have impossible : Except.error 7 = (Except.error 8 : Except Nat ByteArray) :=
      (halted _).symm.trans (Entry.result h)
    cases impossible
  · exact (criterion _ _ _ _ _ _ _ _ _ _ (read k threshold) rfl ⟨rfl,rfl,rfl⟩ rfl rfl).mpr
      (.inr ⟨7,fail,rfl⟩)

/-- This failure rules out the advertised claim for *any* continuation. -/
theorem obstruction {T : LinkRoutes.Types} {P R D L : Type} (mode : Bool)
    (r : Native T Nat Unit P R D L) :
    ¬ SystemEquivalentIfFor DriverGnuDomain.inv DriverScopeDisk.Scope
      (caller (constant failed) 7 none mode base view none id toString r).link := by
  intro eqv
  have safe := necessary _ _ _ _ _ _ _ _ _ _ eqv (read .caller threshold)
  obtain ⟨h,ok⟩ := (DriverEntryExisting.before_iff _).mpr safe
  have bad : before (atDisk (constant failed) 7 (disk .caller threshold))
      (disk .caller threshold) = .error 7 := atLimit .caller failed
  rw [bad] at ok
  cases ok

#print axioms guaranteed
#print axioms capped
#print axioms oneByte
#print axioms counterexample
#print axioms obstruction
end LinkReference.Equivalence.DriverExistingSetup.Controls
