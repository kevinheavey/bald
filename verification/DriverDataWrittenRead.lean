import DriverDataWrittenMeans
import DriverDomainByteControls

/-! Follow the actual RIP-relative operand through the reopened PT_LOADs.
The control replaces only the provider's byte with the caller's byte. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkReference LinkObjects Relr.Elf LinkEvaluate SystemLink.Meaning
open DataSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Use the signed displacement reader from the meaning check, including
the four-byte advance from the operand to the next instruction. -/
def targetByte (c : Case) : Option Nat :=
  (c.leads 0x401003).bind fun a => c.number a 1

def ReadBack (b : ByteArray) (c : Case) : Prop :=
  c.bytes = b ∧ c.view.allows 5 0x401000 8 = true ∧
  c.view.allows 2 0x401000 8 = false ∧
  c.has 0x401000 [72,141,5,250,15,0,0,195] = true ∧
  c.near 0x401003 4 = some 0x1003 ∧ number b 0x1003 4 = 0xffa ∧
  c.displacement 0x401003 4 = some 0xffa ∧ c.leads 0x401003 = some 0x402001 ∧
  c.view.allows 6 0x402000 2 = true ∧ c.view.allows 1 0x402000 2 = false ∧
  c.near 0x402001 1 = some 0x2001 ∧ bytes b 0x2001 = 6 ∧
  c.number 0x402000 1 = some 5 ∧ targetByte c = some 6

theorem readBack : ReadBack own case := by
  rw [← file_is]
  unfold ReadBack
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [targetByte,Case.leads,Case.displacement,Case.number,Case.has,
      near_eq,number,bytes_eq,show case.view = view from rfl,
      show bytes file = fun p => whole >>> (8*p) % 256 from funext file_bytes]
    kernel_rfl

noncomputable def wrong : ByteArray := file.set! 0x2001 5
attribute [local cbv_opaque] wrong

private theorem wrong_size : wrong.size = length := by
  rw [wrong,ByteArray.size_set!,file_size]

private theorem wrong_bytes (p : Nat) : bytes wrong p =
    if 0x2001 = p ∧ p < length then 5 else whole >>> (8*p) % 256 := by
  rw [wrong,DriverDomainByteControls.setByte,file_size,file_bytes]
  rfl

private theorem wrong_get (p : Nat) : wrong.get! p = UInt8.ofNat
    (if 0x2001 = p ∧ p < length then 5 else whole >>> (8*p) % 256) := by
  rw [SparseFile.get_byte,wrong_bytes]

attribute [local cbv_eval] wrong_size wrong_bytes wrong_get
evaluated rereadWrong : ResultOf SystemLink.View :=
  SystemLink.View.read wrong .x86 image.startup

theorem sameView : SystemLink.View.read wrong .x86 image.startup = .ok view := by
  rw [rereadWrong_is]; rfl

noncomputable def damaged : File :=
  ⟨wrong,view,(SystemLink.View.read_sound sameView).1,view.spans wrong,rfl⟩

theorem opensWrong : File.open wrong image.startup = .ok damaged := by
  unfold File.open
  split
  · rename_i v h
    cases sameView.symm.trans h; rfl
  · rename_i e h; cases sameView.symm.trans h

noncomputable def bad : Case := {case with file := damaged}

private theorem bad_near (a n : Nat) : bad.near a n = case.near a n := by
  rw [near_eq,Case.near,SystemLink.View.offset,show bad.bytes.size = length from wrong_size]
  rfl

private theorem bad_bytes : bytes bad.bytes = fun p =>
    if 0x2001 = p ∧ p < length then 5 else whole >>> (8*p) % 256 := funext wrong_bytes

theorem rejects : bad.sections = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have mem : (4,0x402001) ∈ bad.present := by
    change (4,0x402001) ∈ case.present
    rw [present_is]; decide +kernel
  have h := List.all_eq_true.mp ok _ mem
  have fail : bad.holds 4 0x402001 = false := by
    simp only [Case.holds,bad_near,near_eq,Case.copies,bad_bytes]
    kernel_rfl
  change (!Case.whole (bad.data 4) || bad.holds 4 0x402001) = true at h
  rw [fail,show Case.whole (bad.data 4) = true from by kernel_rfl] at h
  contradiction

theorem control : wrong = own.set! 0x2001 5 ∧ File.open wrong image.startup = .ok damaged ∧
    bad.leads 0x401003 = some 0x402001 ∧ targetByte bad = some 5 ∧
    targetByte bad ≠ targetByte case ∧ case.sections = true ∧ bad.sections = false := by
  have lead : bad.leads 0x401003 = some 0x402001 := by
    simp only [Case.leads,Case.displacement,Case.number,bad_near,near_eq,number,bad_bytes]
    kernel_rfl
  have value : targetByte bad = some 5 := by
    simp only [targetByte,lead,Option.bind_some,Case.number,bad_near,near_eq,number,bad_bytes]
    kernel_rfl
  refine ⟨by rw [← file_is]; rfl,opensWrong,lead,value,?_,ok_sections,rejects⟩
  rw [value,show targetByte case = some 6 from by
    simp only [targetByte,Case.leads,Case.displacement,Case.number,near_eq,number,bytes_eq]
    kernel_rfl]
  decide

#print axioms readBack
#print axioms control
end LinkReference.Equivalence.DriverGnuDomain.DataWritten
