import DriverDomainByteControls
import DriverRelaDest
import DriverGnuDomainExamples
import SystemExampleReadSecond

/-! Change only the low byte of the first r_offset in the GNU assembler
object. These are scan controls, not claims about executing the edited code. -/
namespace LinkReference.Equivalence.DriverRelaDest.Controls
open DriverGnuDomain DriverPositiveExample
open DriverRouteEvidence.Witness (args o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def bytesAt (off : UInt8) := PC.first.set! 168 off

def disk (off : UInt8) : CoreLink.Files where
  read path := if path = "a.o" then some (bytesAt off) else
    if path = "b.o" then some LinkShared.second else none

open DriverDomainByteControls

-- The original offset is 3. Check both edits against the entire object once.
private def packed (off : UInt8) := PC.oneNumber + (off.toNat - 3) * 256^168

private theorem edits :
    bytesAt 4 = image 760 (packed 4) ∧ bytesAt 5 = image 760 (packed 5) :=
  ⟨checkedImage _ _ (by kernel_rfl),checkedImage _ _ (by kernel_rfl)⟩

reach named from DriverGnuDomain in LinkReference.Equivalence.DriverGnuDomain

private theorem regularEdits : regular (bytesAt 4) = true ∧ regular (bytesAt 5) = true := by
  rw [edits.1,edits.2]
  delta regular DriverGnuDomain.header smallSection named
    SystemLink.isElf LinkReference.Command.slim Relr.Elf.number
  simp only [imageSize,funext (imageByte 760 (packed 4)),funext (imageByte 760 (packed 5))]
  decide +kernel

/-- Raw membership does not distinguish these offsets. -/
theorem admitted : Domain (disk 4) args ∧ Domain (disk 5) args :=
  ⟨pair regularEdits.1,pair regularEdits.2⟩

open SystemLink

noncomputable def callerAt (off : UInt8) : ObjectFile :=
  let text := PC.a0.sections[1]!
  let changed := {text with relocs := #[⟨off.toNat,2,2,-4,none,none⟩]}
  {PC.a0 with bytes := PC.one.set! 168 off, sections := PC.a0.sections.set! 1 changed}

open Relr.Elf Relr.Elf.Objects in
theorem reads :
    ObjectFile.read "a.o" (bytesAt 4) = .ok (callerAt 4) ∧
    ObjectFile.read "a.o" (bytesAt 5) = .ok (callerAt 5) := by
  -- Expose reads under the parser, leaving its array matches intact.
  rw [SystemExample.plain_is,SystemExample.plain_is,edits.1,edits.2]
  delta SystemExample.plain SystemLink.Machine.ofFile SystemLink.Machine.read
    Format.of Format.readInfo Format.sectionCount Format.sectionNames Format.sections
    Format.readSection Format.sectionAlign Format.readSymbol Format.address Format.number
    nameAt stringAt number
  simp -iota only [imageSize, imageExtract,
    funext (imageByte 760 (packed 4)), funext (imageByte 760 (packed 5))]
  -- Restore the actual arrays for the remaining object fields.
  rw [← edits.1,← edits.2]
  unfold callerAt
  rw [PC.one_is]
  constructor <;> kernel_rfl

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
