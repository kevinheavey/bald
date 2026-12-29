import DriverDriveSetup
import DriverDriveImplicit
import DriverRefusalDiskCases
import DriverScopeJoinRoute

/-! One disk-indexed caller for the stripped GNU pair. The setup below is
the right side of DriverIntakeBoth.unchanged (installAt at true). The setup
and implicit leaves of the incoming Aux may both fail unconditionally.

The cut starts at link_full, with the command projections of DriverDriveSetup
and stable regular-file metadata. Reads alone does not exclude an old output.
The ordinary command has no CLI script order or sections. Keep the actual
expanded script vector in the view until the worker observation is supplied.
No command equality, member processing or load is inferred here. -/
namespace LinkReference.Equivalence.DriverSetupEntry
open CoreLink (Files)
open DriverProductionObserve (Native Entry)
open DriverDriveSites (Aux project)
open DriverFreshExits (argv)
open DriverScopeDisk (Scope Reads)
open DriverUnifiedScope (InputKind)
open DriverScopeJoin (Caller)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : LinkRoutes.Types} {ε G P R D L C E U H X Stage : Type}
  {fs : Files} {k : InputKind} {g : G} {pop : P}

abbrev View := DriverDriveImplicit.Entry

/-- The frame at bb61 uses the transaction and handle from the setup site.
The common/ELF records, payloads and cache path remain observable. -/
def frame (tx : X) (handle : Option H) (v : G → View C E U H X) (g : G) : View C E U H X :=
  {v g with transaction := tx, layout := handle}

variable (io : DriverDriveSetup.Output ε H X Stage) (tx : X) (estimate : Option UInt64)
  (s : Aux ε G) (v : G → View C E U H X)

/-- Share the setup return with the implicit site. If the partial setup
interpreter cannot supply a handle, retain the original implicit leaf. -/
def aux (disk : Files) :=
  let base := DriverDriveSetup.install io tx false estimate s
  match DriverDriveSetup.prepopulate io tx false estimate ((disk.read "out").map ByteArray.size) with
  | some (.ok handle) => DriverDriveImplicit.install base (frame tx handle v)
  | _ => base

/-- Execute the two returns before erasing the layout handle and the
borrowed arguments. In particular the cache side-file attempt and the
whole units list are determined even when the old leaves would fail. -/
theorem beforeMember (missing : fs.read "out" = none)
    (scripts : (v g).scripts = []) (order : (v g).cliOrder = none)
    (sections : (v g).sections = none) :
    DriverDriveSetup.prepopulate io tx false estimate ((fs.read "out").map ByteArray.size) =
      some (.ok none) ∧
    DriverDriveImplicit.original (frame tx none v g) =
      some (frame tx none v g, ((v g).common,(v g).elf), (v g).units, (v g).cachePath) ∧
    (aux io tx estimate s v fs).setup fs argv = .ok () ∧
    (aux io tx estimate s v fs).implicitArgs g = .ok () := by
  have fresh : DriverDriveImplicit.Fresh (frame tx none v g) := ⟨scripts,order,sections⟩
  have prepared : DriverDriveSetup.prepopulate io tx false estimate
      ((fs.read "out").map ByteArray.size) = some (.ok none) := by
    rw [missing]
    exact DriverDriveSetup.fresh io tx false estimate
  refine ⟨prepared,DriverDriveImplicit.originalArgs _ fresh,?_⟩
  rw [aux,prepared]
  exact ⟨DriverDriveSetup.ready io tx false estimate s fs missing,
    DriverDriveImplicit.implicitArgs (DriverDriveSetup.install io tx false estimate s)
      (frame tx none v) g fresh⟩

theorem memberPreserved (disk : Files) :
    (aux io tx estimate s v disk).member = s.member := by
  unfold aux
  split <;> rfl

variable (root : Option String) (other : String → String) (display : ε → String)
  (r : Native T ε G P R D L)

def sites (disk : Files) :=
  project r (DriverDriveRefusal.install (aux io tx estimate s v disk) disk
    (DriverRefusalDisk.resolve root other) display) disk

def caller : Caller r :=
  ⟨fun d => (sites io tx estimate s v root other display r d).run d,
    fun d => (sites io tx estimate s v root other display r d).expanded⟩

local notation "u" => caller io tx estimate s v root other display r

/-- The exact entry field of Execution, without a premise on either
caller return. The same disk determines the setup, expansion and error
context. The old member action is retained. -/
theorem entry (read : Reads fs k) (missing : fs.read "out" = none)
    (opened : r.expand fs argv = .ok g) (fresh : DriverDriveImplicit.Fresh (v g))
    (member : s.member g = .ok g) (loaded : r.load g = .ok pop) :
    Entry {r with run := (u).run, expanded := (u).expanded fs} fs argv g pop := by
  have scope : Scope fs argv := ⟨rfl,k,read⟩
  obtain ⟨_,_,ready,passed⟩ :=
    beforeMember io tx estimate s v missing fresh.1 fresh.2.1 fresh.2.2
  have same : (aux io tx estimate s v fs).member g = .ok g := by
    rw [memberPreserved,member]
  have e := DriverRefusalDisk.entry root other (aux io tx estimate s v fs) display r
    ready opened ⟨passed,same⟩ loaded scope
  exact ⟨e.run,opened,e.expanded,loaded⟩

#print axioms beforeMember
#print axioms memberPreserved
#print axioms entry
end LinkReference.Equivalence.DriverSetupEntry
