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
  .empty |> push 4 name |> push 4 kind |> push 8 flags |> push 8 addr |> push 8 off |>
    push 8 len |> push 8 0 |> push 8 align |> push 8 0

private def segment (kind flags off addr len align : Nat) : ByteArray :=
  .empty |> push 4 kind |> push 4 flags |> push 8 off |> push 8 addr |> push 8 addr |>
    push 8 len |> push 8 len |> push 8 align

def own : ByteArray :=
  let head := (⟨#[127,69,76,70,2,1,1]⟩ ++ zeros 9 : ByteArray) |>
    push 2 2 |> push 2 62 |> push 4 1 |> push 8 0x200170 |> push 8 64 |> push 8 424 |>
    push 4 0 |> push 2 64 |> push 2 56 |> push 2 5 |> push 2 64 |> push 2 4 |> push 2 3
  let code : ByteArray := ⟨#[0xb8,60,0,0,0,0x31,0xff,0x0f,5]⟩
  head ++ segment 6 4 64 0x200040 280 8 ++ segment 1 4 0 0x200000 364 16 ++
    segment 1 5 368 0x200170 9 16 ++ segment 0x6474e551 6 0 0 0 0 ++ segment 4 4 344 0x200158 20 4 ++
    idNote 4 ++ zeros 4 ++ code ++ zeros 7 ++ ascii "\x00.note.gnu.build-id\x00.text\x00.shstrtab\x00" ++ zeros 4 ++
    zeros 64 ++ shdr 1 7 2 0x200158 344 20 4 ++ shdr 20 1 6 0x200170 368 9 4 ++ shdr 26 3 0 0 384 36 1

def hex : Note := ⟨344,0,⟨#[0xde,0xad,0xbe,0xef]⟩⟩
/-- Evaluate the read and row lookup together for the kernel witness. -/
private def check : Bool :=
  match Image.read own with
  | .error _ => false
  | .ok x =>
    match x.rows[1]? with
    | none => false
    | some r => decide (x.file = own ∧ x.cut = 377 ∧ r.allocated = true ∧ r.name = ascii idName ∧
        (∀ i : Fin x.rows.size, x.rows[i.val].allocated = true → x.rows[i.val].name = ascii idName → i.val = 1) ∧
        r.kind = 7 ∧ r.start = 344 ∧ r.size = 20 ∧ r.start + r.size ≤ own.size ∧
        (Format.of own).number own r.start 4 = 4 ∧ (Format.of own).number own (r.start+4) 4 = 4)

private theorem checked : check = true := by decide +kernel

theorem dedicated : ∃ x r, Dedicated own hex x 1 r ∧ x.cut = 377 := by
  have h := checked
  unfold check at h
  split at h
  · cases h
  next x read =>
    split at h
    · cases h
    next r row =>
      obtain ⟨file,cut,allocated,named,unique,kind,start,size,fits,owner,width⟩ := of_decide_eq_true h
      exact ⟨x,r,⟨read,file,row,allocated,named,unique,kind,start,rfl,size,fits,owner,width⟩,cut⟩

theorem changed : ∃ out, identify (some hex) own = some out ∧ LinkFinish.Extends own out ∧ out ≠ own := by
  obtain ⟨_,_,note,_⟩ := dedicated
  obtain ⟨out,run,ext,inside⟩ := enabled note
  refine ⟨out,run,ext,?_⟩
  intro eq
  rw [eq] at inside
  exact (by decide +kernel : own.extract hex.descriptor (hex.descriptor+hex.payload.size) ≠ hex.payload) inside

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

theorem before : ¬ LinkFinish.Extends own (own.set! 359 1) :=
  protected_byte (i := 359) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

theorem after : ¬ LinkFinish.Extends own (own.set! 364 1) :=
  protected_byte (i := 364) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

theorem code : ¬ LinkFinish.Extends own (own.set! 368 1) :=
  protected_byte (i := 368) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

example : own.size = 680 := by decide +kernel
example : identify none own = some own := rfl
example : identify (some { hex with offset := 661 }) own = none := by decide +kernel

#print axioms changed
#print axioms before
#print axioms after
#print axioms code
end DriverFinish.Witness
