import GotProgram
import SectionMeans
import FieldPlaces
import GotWords

/-! A static program that was linked without relaxation: its code loads the addresses of the function `f` and of the weak function `g` from the GOT, and calls `g`, which is missing. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
namespace KeptProgram

/-- `f: ret`, at offset 4 `mov 21(%rip), %rax`, `mov 22(%rip), %rax`, `call 0`, `ret`. Behind the code is the GOT with the address of `f` and zero. -/
def loaded : List Nat := [0xc3,0x90,0x90,0x90, 0x48,0x8b,0x05,21,0,0,0, 0x48,0x8b,0x05,22,0,0,0, 0xe8,0x39,0xff,0xbf,0xff, 0xc3, 0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0, 2,0,62,0,1,0,0,0,0xb4,0,0x40,0,0,0,0,0, 64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0, 0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0, 224,0,0,0,0,0,0,0,224,0,0,0,0,0,0,0, 0,0x10,0,0,0,0,0,0]++List.replicate 56 0++loaded++[0xb0,0,0x40,0,0,0,0,0]++List.replicate 8 0

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.machine == .x86 && v.entries == [] && v.offset bytes 0x4000b0 32 == some 176 && v.allows 5 0x4000b0 32 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x4000b0+32 && 0x4000b0 < s.vaddr+s.memsz) && v.offset bytes 0x4000d0 8 == some 208 && v.offset bytes 0x4000d8 8 == some 216

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := GotProgram.opened (by decide +kernel)

def relocations : Array Reloc := #[{offset := 7, code := 42, symbol := 1, addend := -4},{offset := 14, code := 42, symbol := 2, addend := -4},{offset := 19, code := 4, symbol := 2, addend := -4}]
def text : List Nat := [0xc3,0x90,0x90,0x90, 0x48,0x8b,0x05,0,0,0,0, 0x48,0x8b,0x05,0,0,0,0, 0xe8,0,0,0,0, 0xc3, 0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def code : Contribution := ⟨1,".text",1,6,16,32,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code],
                            symbols := #[default,⟨"f",0,2,0,.inside 1,0,1,0⟩,⟨"g",2,0,0,.undefined,0,0,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := ({} : Std.HashMap Section Nat).insert (0,1) 0x4000b0}
def case (f : File) : Case := ⟨program,places,f⟩

/-- The layout has `f` at the start of its section, and lacks `g`. -/
theorem here (f : File) : FieldPlaces.Here (case f) ((case f).link.key 0 1) 0x4000b0 ∧ FieldPlaces.Here (case f) ((case f).link.key 0 2) 0 := by
  have still {n : Nat} (dynamic : program.plan.dynamic (program.link.key 0 n) = false) : (case f).dynamic ((case f).link.key 0 n) = false := by
    unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 n) = false from dynamic]; rfl
  constructor
  · refine .inside (off := 0) (still (by decide +kernel)) ?_ (show program.link.place (program.link.key 0 1) = .inside 0 1 0 by decide +kernel)
      (show Case.mergeable (program.link.source.files[0]!.sections[1]!) = false by decide +kernel) (by change places.base[((0,1) : Section)]? = some 0x4000b0; simp [places])
    unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 1) = 2 from (by decide +kernel : program.plan.kind (program.link.key 0 1) = 2)]; simp
  · exact .missing (still (by decide +kernel)) (show program.link.place (program.link.key 0 2) = .missing by decide +kernel)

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
  still : ∀ a n, c.file.still a n = true
  constant : c.constant 0x4000b0 32 5 = true
  /-- The words of the GOT. -/
  words : c.view.word c.bytes 0x4000d0 = some (.fixed 0x4000b0) ∧ c.view.word c.bytes 0x4000d8 = some (.fixed 0)

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨machine,entries⟩,near⟩,allows⟩,writes⟩,kind⟩,closed⟩,one⟩,two⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have free : (case f).writable 0x4000b0 32 = false := by rw [Case.writable_plain (case f) rfl]; exact closed
  have still (a n : Nat) : (case f).file.still a n = true := by
    unfold File.still
    rw [show (case f).file.view.writes (case f).file.bytes = [] from by rw [show (case f).file.bytes = bytes from own]; exact writes]; rfl
  have stays {a p n : Nat} (at_ : f.view.offset bytes a 8 = some p) (is : Relr.Elf.number bytes p 8 = n) : GotWords.Stays (case f) a n := by
    refine ⟨GotWords.unlisted (by rw [show (case f).view.entries = [] from entries]; simp),?_,still a 8⟩
    unfold Case.number Case.near
    rw [bytes_,show (case f).view.offset bytes a 8 = some p from at_,Option.map_some,is]
  exact {
    placed := {aligned := by decide, stored := by decide, near := by unfold Case.near; rw [bytes_]; exact near, noted := rfl, threaded := nofun, allows := allows, closed := .inr (.inl free)}
    bytes := by rw [bytes_]; decide +kernel, kind := kind, machine := machine, entries := entries, writes := by rw [bytes_]; exact writes, still := still
    constant := by
      unfold Case.constant
      rw [free,show (case f).view.allows 5 0x4000b0 32 = true from allows,still]; rfl
    words := ⟨GotWords.word_stays machine (stays one (by decide +kernel)),GotWords.word_stays machine (stays two (by decide +kernel))⟩ }

end KeptProgram
