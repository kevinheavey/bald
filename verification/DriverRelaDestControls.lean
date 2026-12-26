import DriverRelaDest
import DriverGnuDomainExamples
import SystemExampleReadSecond

/-! Change only the low byte of the first r_offset in the GNU assembler
object. These are scan controls, not claims about executing the edited code. -/
namespace LinkReference.Equivalence.DriverRelaDest.Controls
open DriverGnuDomain DriverPositiveExample SystemLink
open DriverRouteEvidence.Witness (args o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def bytesAt (off : UInt8) := PC.first.set! 168 off

def disk (off : UInt8) : CoreLink.Files where
  read path := if path = "a.o" then some (bytesAt off) else
    if path = "b.o" then some LinkShared.second else none

/-- Raw membership does not distinguish these offsets. -/
theorem admitted : Domain (disk 4) args ∧ Domain (disk 5) args :=
  ⟨pair (a := bytesAt 4) (by decide +kernel),pair (a := bytesAt 5) (by decide +kernel)⟩

noncomputable def callerAt (off : UInt8) : ObjectFile :=
  let text := PC.a0.sections[1]!
  let changed := {text with relocs := #[⟨off.toNat,2,2,-4,none,none⟩]}
  {PC.a0 with bytes := PC.one.set! 168 off, sections := PC.a0.sections.set! 1 changed}

theorem reads :
    ObjectFile.read "a.o" (bytesAt 4) = .ok (callerAt 4) ∧
    ObjectFile.read "a.o" (bytesAt 5) = .ok (callerAt 5) := by
  constructor <;> rw [SystemExample.plain_is] <;> unfold callerAt <;>
    rw [PC.one_is] <;> kernel_rfl

/-- Run name resolution, live section selection and the reference scan
with the fixed-address command settings and the original provider. -/
noncomputable def scan (b : ByteArray) : CoreLink.Result Unit := do
  let caller ← ObjectFile.read "a.o" b
  let callee ← ObjectFile.read "b.o" LinkShared.second
  let inputs := [Input.object caller,Input.object callee]
  let (fate,index) ← settleNames o1 inputs
  let (kept,atoms) ← trim inputs fate index
  let _ ← Plan.scan kept.options kept.link atoms.toArray
  return ()

attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

theorem atEnd : scan (bytesAt 4) = .ok () := by
  unfold scan
  rw [reads.1,SystemExample.read_b]
  cbv

theorem crossing : scan (bytesAt 5) =
    .error "a.o: relocation type 2 in .text is outside the section" := by
  unfold scan
  rw [reads.2,SystemExample.read_b]
  cbv

#print axioms admitted
#print axioms reads
#print axioms atEnd
#print axioms crossing
end LinkReference.Equivalence.DriverRelaDest.Controls
