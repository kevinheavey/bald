import DriverEntryExistingMir
import DriverScopeDisk
import DriverScopeJoinRoute

/-! The setup cut for the same stripped ld.bfd caller as
DriverScopeJoin.Execution.entry. Keep the caller and its error exits
fixed. The two projection equations describe the branches of
DriverDriveSites.fullResult and expandedResult before simplifying any
return. Identifying them with the native run (including the source
projection in DriverEntryExistingSetup) remains a separate obligation.
The partial DriverDriveSetup.layout cannot be used unchanged here:
it delegates even a one-byte old output to the old setup leaf. -/
namespace LinkReference.Equivalence.DriverEntryExisting
open CoreLink (Files)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads)
open DriverUnifiedScope (InputKind)
open DriverProductionObserve (Native Entry)
open DriverScopeJoin (Caller)

variable {ε H G P R D L : Type} {T : LinkRoutes.Types}
  {fs : Files} {k : InputKind} {g : G} {pop : P}

def before (io : Request → Effects ε H) (fs : Files) :=
  setup io ((fs.read "out").map ByteArray.size)

/-- Exactly the IO conditions for reaching expansion. Independent of
the old contents except for length. The IO observations themselves can
depend on the whole disk, transaction, permissions and file identity. -/
theorem before_iff (io : Request → Effects ε H) :
    (∃ h, before io fs = .ok h) ↔
      ∀ old, fs.read "out" = some old → threshold ≤ old.size →
        readyIO (io ⟨(min old.size (8 <<< 30),min old.size (8 <<< 30)),
          if old.size < 512 <<< 20 then 4 else 16⟩) := by
  unfold before setup
  cases fs.read "out" with
  | none => simp
  | some old =>
    by_cases large : threshold ≤ old.size
    · simp [large,scheduled large,started]
    · simp [large,(skipped old.size).mpr (Nat.lt_of_not_ge large)]

/-- In particular no guard, metadata on a handle, mapping or successful
fallback leaf is needed below the threshold, even for a nonempty file. -/
theorem prior (io : Request → Effects ε H) {old : ByteArray}
    (present : fs.read "out" = some old) (lt : old.size < threshold) :
    before io fs = .ok none := by
  rw [before,present,Option.map_some]
  exact small io lt

/-- The same setup result on an existing regular file in both profiles.
The absence of an interpreter result cannot select an old caller leaf. -/
theorem existing (io : Request → Effects ε H) (mode : Bool) {old : ByteArray}
    (present : fs.read "out" = some old) :
    Mir.replay io mode old.size = some (before io fs) := by
  rw [before,present,Option.map_some,Mir.replay_eq]

/-- The old missing-output premise is false on members of every input
class, including disks on which setup succeeds for *every* IO outcome. -/
theorem witness (k : InputKind) :
    ∃ d : Files, Reads d k ∧ d.known "out" = true ∧ d.read "out" ≠ none ∧
      ∀ io : Request → Effects ε H, before io d = .ok none := by
  let old : ByteArray := ⟨#[255]⟩
  let d := DriverScopeDisk.overlay {read := fun _ => some old} k
  exact ⟨d,DriverScopeDisk.overlayReads _ k,rfl,by change some old ≠ none; simp,
    fun io => prior io (old := old) rfl (by decide +kernel)⟩

/-- Retain the incoming setup observation for an unsupported replay,
as in DriverDriveSetup.install. On missing metadata use the already
covered fresh return. -/
def installed (mode : Bool) (io : Request → Effects ε H) (fs : Files)
    (fallback : Except ε (Option H)) : Except ε (Option H) :=
  match fs.read "out" with
  | none => .ok none
  | some old => (Mir.replay io mode old.size).getD fallback

theorem installed_eq (mode : Bool) (io : Request → Effects ε H) (fs : Files)
    (fallback : Except ε (Option H)) :
    installed mode io fs fallback = before io fs := by
  rw [installed]
  cases present : fs.read "out" with
  | none => rw [before,present]; rfl
  | some old => simp only [existing io mode present,Option.getD_some]

variable {r : Native T ε G P R D L} {u : Caller r}

/-- Branches before erasing the optional layout. A setup error returns
before expand. The same handle goes to the script/implicit site. -/
def full (u : Caller r) (fs : Files) (mode : Bool) (io : Request → Effects ε H)
    (fallback : Except ε (Option H))
    (implicitArgs : Option H → G → Except ε Unit) (member : G → Except ε G) :=
  (installed mode io fs fallback).bind fun h =>
    (r.expand fs argv).bind fun group =>
      (implicitArgs h group).bind fun _ => (member group).bind (u.expanded fs)

/-- Reduce the exact entry field for an arbitrary surrounding disk.
The only setup hypotheses concern reached primitive IO. The caller still
owes command and branch correspondence, the direct-group facts and load.
Context is the finish-error transformation, identity on these operands
as in DriverRefusalDisk.contextEq. -/
theorem entry (read : Reads fs k) (mode : Bool) (io : Request → Effects ε H)
    (fallback : Except ε (Option H))
    (implicitArgs : Option H → G → Except ε Unit) (member : G → Except ε G)
    (context : ε → ε)
    (outer : DriverScopeDisk.Scope fs argv →
      u.run fs argv = full u fs mode io fallback implicitArgs member)
    (inner : u.expanded fs g = (r.load g).bind fun p => (r.finish p).mapError context)
    (plain : ∀ e, r.finish pop = .error e → context e = e)
    (safe : ∀ old, fs.read "out" = some old → threshold ≤ old.size →
      readyIO (io ⟨(min old.size (8 <<< 30),min old.size (8 <<< 30)),
        if old.size < 512 <<< 20 then 4 else 16⟩))
    (opened : r.expand fs argv = .ok g)
    (direct : ∀ h, before io fs = .ok h → implicitArgs h g = .ok ())
    (same : member g = .ok g) (loaded : r.load g = .ok pop) :
    Entry {r with run := u.run, expanded := u.expanded fs} fs argv g pop := by
  obtain ⟨h,ready⟩ := (before_iff io).mpr safe
  refine ⟨?_,opened,?_,loaded⟩
  · change u.run fs argv = (r.expand fs argv).bind (u.expanded fs)
    rw [outer ⟨rfl,k,read⟩,full,installed_eq,ready,opened]
    simp only [Except.bind,direct h ready,same]
  · change u.expanded fs g = (r.load g).bind r.finish
    rw [inner,loaded,Except.bind,Except.bind]
    cases f : r.finish pop with
    | ok => rfl
    | error e => simp [Except.mapError,plain e f]

#print axioms before_iff
#print axioms existing
#print axioms prior
#print axioms witness
#print axioms installed_eq
#print axioms entry
end LinkReference.Equivalence.DriverEntryExisting
