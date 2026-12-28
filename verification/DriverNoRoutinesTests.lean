import DriverNoRoutinesStage
import ElfFormat

namespace DriverNoRoutines.Tests
open Relr.Elf

def code : List UInt8 := [0x31,0xff,0xb8,60,0,0,0,0x0f,0x05]

/-- A static RX load with nine bytes of exit code and a separate section
directory. Change only the code row's name offset for the controls. -/
def image (name : Nat) : ByteArray :=
  let base := 0x400000
  let file := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 (base+120) ++ digits 8 64 ++ digits 8 160 ++ digits 4 0 ++
    digits 2 64 ++ digits 2 56 ++ digits 2 1 ++ digits 2 64 ++ digits 2 3 ++ digits 2 2
  let load := digits 4 1 ++ digits 4 5 ++ digits 8 0 ++ digits 8 base ++ digits 8 base ++
    digits 8 129 ++ digits 8 129 ++ digits 8 4096
  let names := "\x00.text\x00.init\x00.fini\x00.shstrtab\x00".toUTF8.data.toList
  let sh := fun n kind flags addr off size =>
    digits 4 n ++ digits 4 kind ++ digits 8 flags ++ digits 8 addr ++ digits 8 off ++
    digits 8 size ++ digits 8 0 ++ digits 8 1 ++ digits 8 0
  ⟨(file ++ load ++ code ++ names ++ digits 2 0 ++ digits 64 0 ++
    sh name 1 6 (base+120) 120 9 ++ sh 19 3 0 0 129 29).toArray⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem clean : output (image 1) = true := by decide +kernel

-- A single bad row suffices, regardless of the other directory checks.
private theorem rejected {b : ByteArray} (bad : 1 < Objects.sectionCount b ∧ clearRow b 1 = false) :
    output b = false := by
  rw [Bool.eq_false_iff]
  intro ok
  simp only [output, Bool.and_eq_true] at ok
  exact Bool.noConfusion (bad.2.symm.trans (List.all_eq_true.mp ok.2 1 (List.mem_range.mpr bad.1)))

example : output (image 7) = false := rejected (by decide +kernel)
example : output (image 13) = false := rejected (by decide +kernel)
example : output (image 29) = false := rejected (by decide +kernel)

open SystemLink SystemLink.Meaning
open LinkReference.Equivalence (Delivers Stage)

def program (init fini : Nat) : Selection :=
  let part := fun i name (bytes : List UInt8) => { (default : Contribution) with
    index := i, name, size := bytes.length, data := ⟨bytes.toArray⟩, kind := 1, flags := 6, align := 1 }
  { options := {}, link := ⟨{}, #[]⟩
    atoms := #[⟨0, part 1 ".text" code⟩, ⟨0, part 2 ".init" (digits init 0)⟩,
      ⟨0, part 3 ".fini" (digits fini 0)⟩] }

def places : Places :=
  { startup := some (0,0), base := (∅ : Std.HashMap (Nat × Nat) Nat).insert (0,1) 0x400078 }

def opens (b : ByteArray) : Bool :=
  match File.open b places.startup with
  | .ok f => (f.view.segments.filter (·.kind == 2)).isEmpty && f.view.interp.isNone
  | .error _ => false

example : inputs (program 1 0) = false := by decide +kernel
example : inputs (program 0 1) = false := by decide +kernel

/-- Both zero-sized sections lack addresses. Adding a byte to either
one makes the actual contents obligation fail on the very same file. -/
theorem witness : ∃ f : File,
    Checked ⟨program 0 0, places, f⟩ (image 1) ∧
    Absent ⟨program 0 0, places, f⟩ (image 1) ∧
    ¬ Delivers Stage.contents ⟨program 1 0, places, f⟩ ∧
    ¬ Delivers Stage.contents ⟨program 0 1, places, f⟩ := by
  have ok : opens (image 1) = true := by decide +kernel
  unfold opens at ok
  split at ok
  case h_2 => exact Bool.noConfusion ok
  rename_i f opened
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at ok
  have h : Checked ⟨program 0 0, places, f⟩ (image 1) :=
    ⟨opened, ok.1, ok.2, show inputs (program 0 0) = true by decide +kernel, clean⟩
  refine ⟨f, h, h.absent, ?_, ?_⟩
  · intro delivered
    have bad := required delivered
    have missing : Case.parts ⟨program 1 0, places, f⟩ (·.name == ".init") = none := by
      simp [Case.parts, program, places, code, digits_length, List.range_succ, Std.HashMap.getElem?_insert]
    simp only [Case.routines, List.all_cons, missing, Bool.false_and, Bool.false_eq_true] at bad
  · intro delivered
    have bad := required delivered
    have missing : Case.parts ⟨program 0 1, places, f⟩ (·.name == ".fini") = none := by
      simp [Case.parts, program, places, code, digits_length, List.range_succ, Std.HashMap.getElem?_insert]
    simp only [Case.routines, List.all_cons, missing, Bool.and_false, Bool.false_and, Bool.false_eq_true] at bad

#print axioms Checked.absent
#print axioms Checked.contents
#print axioms witness

end DriverNoRoutines.Tests
