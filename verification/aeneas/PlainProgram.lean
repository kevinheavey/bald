import GotProgram
import SectionMeans
import FieldPlaces

/-! A static program whose section of code has four relocations: a call of the function `f` at its start, the address of the constant `y` behind the section, once as a distance and once as a
number, and a word with the address of `f`. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
namespace PlainProgram

/-- `f: ret`, at offset 4 `call f`, `lea y(%rip), %rax`, `mov $y, %eax`, `ret`, and at offset 24 a word with the address of `f`. Then `y`. -/
def loaded : List Nat := [0xc3,0x90,0x90,0x90, 0xe8,0xf7,0xff,0xff,0xff, 0x48,0x8d,0x05,16,0,0,0, 0xb8,0xd0,0,0x40,0, 0xc3, 0x90,0x90, 0xb0,0,0x40,0,0,0,0,0]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0, 2,0,62,0,1,0,0,0,0xb4,0,0x40,0,0,0,0,0, 64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0, 0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0, 216,0,0,0,0,0,0,0,216,0,0,0,0,0,0,0, 0,0x10,0,0,0,0,0,0]++List.replicate 56 0++loaded++[42,0,0,0,0,0,0,0]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.machine == .x86 && v.entries == [] && v.offset bytes 0x4000b0 32 == some 176 && v.allows 5 0x4000b0 32 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x4000b0+32 && 0x4000b0 < s.vaddr+s.memsz)

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := GotProgram.opened (by decide +kernel)

def relocations : Array Reloc := #[{offset := 5, code := 4, symbol := 1, addend := -4},{offset := 12, code := 2, symbol := 2, addend := -4},{offset := 17, code := 10, symbol := 2, addend := 0},
  {offset := 24, code := 1, symbol := 1, addend := 0}]
def text : List Nat := [0xc3,0x90,0x90,0x90, 0xe8,0,0,0,0, 0x48,0x8d,0x05,0,0,0,0, 0xb8,0,0,0,0, 0xc3, 0x90,0x90, 0,0,0,0,0,0,0,0]
def code : Contribution := ⟨1,".text",1,6,16,32,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def constant : Contribution := ⟨2,".rodata",1,2,8,8,0,0,⟨#[42,0,0,0,0,0,0,0]⟩,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code,constant],
                            symbols := #[default,⟨"f",0,2,0,.inside 1,0,1,0⟩,⟨"y",0,1,0,.inside 2,0,8,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩,⟨0,constant⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := (({} : Std.HashMap Section Nat).insert (0,1) 0x4000b0).insert (0,2) 0x4000d0}
def case (f : File) : Case := ⟨program,places,f⟩

/-- The layout has both symbols at the start of their sections. -/
theorem here (f : File) : FieldPlaces.Here (case f) ((case f).link.key 0 1) 0x4000b0 ∧ FieldPlaces.Here (case f) ((case f).link.key 0 2) 0x4000d0 := by
  have make {n s a k : Nat} (place : program.link.place (program.link.key 0 n) = .inside 0 s 0) (dynamic : program.plan.dynamic (program.link.key 0 n) = false)
      (kind : program.plan.kind (program.link.key 0 n) = k) (other : k ≠ 10) (single : Case.mergeable (program.link.source.files[0]!.sections[s]!) = false) (home : places.base[((0,s) : Section)]? = some a) :
      FieldPlaces.Here (case f) ((case f).link.key 0 n) (a+0) := by
    refine .inside ?_ ?_ place single home
    · unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 n) = false from dynamic]; rfl
    · unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 n) = k from kind]; simp [other]
  exact ⟨make (s := 1) (by decide +kernel) (by decide +kernel) (k := 2) (by decide +kernel) (by decide) (by decide +kernel)
      (by unfold places; rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert]; rfl),
    make (s := 2) (by decide +kernel) (by decide +kernel) (k := 1) (by decide +kernel) (by decide) (by decide +kernel) (by simp [places])⟩

theorem data (f : File) : (case f).data 0 = code := by
  unfold Case.data
  change (if (!code.code) = true then code else if (code.size == code.size && code.name == code.name) = true then code else code) = code
  simp

/-- What the layout says about the section, and the file about its bytes. -/
structure There (c : Case) : Prop where
  placed : SectionMeans.Placed c code 0x4000b0 176
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (176+q) = loaded[q]
  kind : c.view.kind = 2
  machine : c.view.machine = .x86
  entries : c.view.entries = []
  writes : c.view.writes c.bytes = []

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨machine,entries⟩,near⟩,allows⟩,writes⟩,kind⟩,closed⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have free : (case f).writable 0x4000b0 32 = false := by rw [Case.writable_plain (case f) rfl]; exact closed
  exact {
    placed := {aligned := by decide, stored := by decide, near := by unfold Case.near; rw [bytes_]; exact near, noted := rfl, threaded := nofun, allows := allows, closed := .inr (.inl free)}
    bytes := by rw [bytes_]; decide +kernel, kind := kind, machine := machine, entries := entries, writes := by rw [bytes_]; exact writes }

end PlainProgram
