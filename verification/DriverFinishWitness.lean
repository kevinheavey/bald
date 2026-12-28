import DriverFinishWriter

/-! A stripped x86-64 ET_EXEC from bald -static -no-pie -s -z max-page-size=16
--build-id=0x00000000, with _start consisting of mov $60,%eax, xor %edi,%edi,
syscall. The second link uses --build-id=0xdeadbeef. -/
namespace DriverFinish.Witness
open LinkFinish LinkEdit Relr.Elf
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def shdr (name kind flags addr off len align : Nat) : ByteArray :=
  ⟨(digits 4 name ++ digits 4 kind ++ digits 8 flags ++ digits 8 addr ++ digits 8 off ++
    digits 8 len ++ digits 8 0 ++ digits 8 align ++ digits 8 0).toArray⟩

private def segment (kind flags off addr len align : Nat) : ByteArray :=
  ⟨(digits 4 kind ++ digits 4 flags ++ digits 8 off ++ digits 8 addr ++ digits 8 addr ++
    digits 8 len ++ digits 8 len ++ digits 8 align).toArray⟩

def own : ByteArray :=
  let head : ByteArray :=
    ⟨([127,69,76,70,2,1,1] ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
      digits 8 0x200170 ++ digits 8 64 ++ digits 8 424 ++ digits 4 0 ++ digits 2 64 ++
      digits 2 56 ++ digits 2 5 ++ digits 2 64 ++ digits 2 4 ++ digits 2 3).toArray⟩
  let code : ByteArray := ⟨#[0xb8,60,0,0,0,0x31,0xff,0x0f,5]⟩
  -- Associate appends to the right so kernel reduction traverses each chunk once.
  [head, segment 6 4 64 0x200040 280 8, segment 1 4 0 0x200000 364 16,
    segment 1 5 368 0x200170 9 16, segment 0x6474e551 6 0 0 0 0, segment 4 4 344 0x200158 20 4,
    idNote 4, zeros 4, code, zeros 7, ascii "\x00.note.gnu.build-id\x00.text\x00.shstrtab\x00", zeros 4,
    zeros 64, shdr 1 7 2 0x200158 344 20 4, shdr 20 1 6 0x200170 368 9 4, shdr 26 3 0 0 384 36 1]
    |>.foldr (· ++ ·) .empty

def hex : Note := ⟨344,0,⟨#[0xde,0xad,0xbe,0xef]⟩⟩
/-- Evaluate the read and row lookup together. The read itself proves file equality
via `read_file`, so the kernel need not compare all 680 bytes again. -/
private def checkFile (b : ByteArray) : Bool :=
  match Image.read b with
  | .error _ => false
  | .ok x =>
    match x.rows[1]? with
    | none => false
    | some r => decide (x.cut = 377 ∧ r.allocated = true ∧ r.name = ascii idName ∧
        (∀ i : Fin x.rows.size, x.rows[i.val].allocated = true → x.rows[i.val].name = ascii idName → i.val = 1) ∧
        r.kind = 7 ∧ r.start = 344 ∧ r.size = 20 ∧ r.start + r.size ≤ b.size ∧
        (Format.of b).number b r.start 4 = 4 ∧ (Format.of b).number b (r.start+4) 4 = 4)

private def check : Bool := checkFile own

private theorem checked : check = true := by decide +kernel

-- Split the read on an abstract file. Splitting on the fixture would make the
-- kernel compute the successful read again when checking the case analysis.
private theorem of_check (b : ByteArray) (h : checkFile b = true) :
    ∃ x r, Dedicated b hex x 1 r ∧ x.cut = 377 := by
  unfold checkFile at h
  split at h
  · cases h
  next x read =>
    split at h
    · cases h
    next r row =>
      obtain ⟨cut,allocated,named,unique,kind,start,size,fits,owner,width⟩ := of_decide_eq_true h
      exact ⟨x,r,⟨read,read_file read,row,allocated,named,unique,kind,start,rfl,size,fits,owner,width⟩,cut⟩

theorem dedicated : ∃ x r, Dedicated own hex x 1 r ∧ x.cut = 377 :=
  of_check own checked

private abbrev ByteChange (i : Nat) : Prop :=
  ¬ directoryField (Format.of own) i ∧ (own.set! i 1).data[i]? ≠ own.data[i]?

-- Share reduction of the fixture across the descriptor and corruption checks.
private theorem controls :
    own.extract hex.descriptor (hex.descriptor+hex.payload.size) ≠ hex.payload ∧
    ByteChange 359 ∧ ByteChange 364 ∧ ByteChange 368 ∧ own.size = 680 ∧
    identify (some { hex with offset := 661 }) own = none := by decide +kernel

theorem changed : ∃ out, identify (some hex) own = some out ∧ LinkFinish.Extends own out ∧ out ≠ own := by
  obtain ⟨_,_,note,_⟩ := dedicated
  obtain ⟨out,run,ext,inside⟩ := enabled note
  refine ⟨out,run,ext,?_⟩
  intro eq
  rw [eq] at inside
  exact controls.1 inside

/-- A differing protected byte contradicts the proposition itself. -/
theorem protected_byte {out : ByteArray} {i : Nat} (lt : i < 377)
    (fixed : ¬ directoryField (Format.of own) i) (apart : i < 360 ∨ 364 ≤ i)
    (bad : out.data[i]? ≠ own.data[i]?) : ¬ LinkFinish.Extends own out := by
  rintro (rfl | ⟨x,read,same⟩)
  · exact bad rfl
  obtain ⟨_,_,note,cut⟩ := dedicated
  rw [note.read] at read
  cases read
  apply bad
  apply same i (by rw [cut]; exact lt) fixed
  intro p n found
  rw [note.located.1] at found
  cases found
  exact apart

private theorem rejects (i : Nat) (lt : i < 377) (apart : i < 360 ∨ 364 ≤ i)
    (change : ByteChange i) : ¬ LinkFinish.Extends own (own.set! i 1) :=
  protected_byte lt change.1 apart change.2

theorem before : ¬ LinkFinish.Extends own (own.set! 359 1) :=
  rejects 359 (by decide) (by decide) controls.2.1

theorem after : ¬ LinkFinish.Extends own (own.set! 364 1) :=
  rejects 364 (by decide) (by decide) controls.2.2.1

theorem code : ¬ LinkFinish.Extends own (own.set! 368 1) :=
  rejects 368 (by decide) (by decide) controls.2.2.2.1

example : own.size = 680 := controls.2.2.2.2.1
example : identify none own = some own := rfl
example : identify (some { hex with offset := 661 }) own = none := controls.2.2.2.2.2

#print axioms changed
#print axioms before
#print axioms after
#print axioms code
end DriverFinish.Witness
