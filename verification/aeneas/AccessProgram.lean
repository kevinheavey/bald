import GotProgram
import SectionMeans
import FieldPlaces

/-! A static program whose code finds the thread-local variable `x` in three ways that ask the loader for more than a program needs: by its own pair of words (general dynamic), by the
block of the module and an offset in it (local dynamic), and by a descriptor. After that it asks for the descriptor of the whole block. A linker replaced all of them by distances from the thread pointer. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace AccessProgram

/-- After `__tls_get_addr: ret` at offset 0: `mov %fs:0, %rax`, `lea -8(%rax), %rax`; `mov %fs:0, %rax`, `lea -8(%rax), %rax`; `mov $-8, %rax`, a `nop` of two bytes;
`mov $0, %rax`, a `nop` of two bytes, `ret`. -/
def loaded : List Nat := [0xc3,0x90,0x90,0x90, 0x64,0x48,0x8b,0x04,0x25,0,0,0,0,0x48,0x8d,0x80,0xf8,0xff,0xff,0xff, 0x66,0x66,0x66,0x64,0x48,0x8b,0x04,0x25,0,0,0,0, 0x48,0x8d,0x80,0xf8,0xff,0xff,0xff,
  0x48,0xc7,0xc0,0xf8,0xff,0xff,0xff, 0x66,0x90, 0x48,0xc7,0xc0,0,0,0,0, 0x66,0x90, 0xc3, 0x90,0x90,0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0, 2,0,62,0,1,0,0,0,0xb4,0,0x40,0,0,0,0,0, 64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,64,0,56,0,2,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0, 0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0, 240,0,0,0,0,0,0,0,240,0,0,0,0,0,0,0, 0,0x10,0,0,0,0,0,0,
  7,0,0,0,4,0,0,0,240,0,0,0,0,0,0,0, 240,0,0x40,0,0,0,0,0,240,0,0x40,0,0,0,0,0, 0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0, 8,0,0,0,0,0,0,0]++loaded

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.offset bytes 0x4000b0 64 == some 176 && v.allows 5 0x4000b0 64 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x4000b0+64 && 0x4000b0 < s.vaddr+s.memsz) && v.template == some (0x4000f0,0,8,8) &&
  v.offset bytes 0x4000b0 63 == some 176 && v.machine == .x86 && v.entries == []

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := GotProgram.opened (by decide +kernel)

def relocations : Array Reloc := #[{offset := 8, code := 19, symbol := 2, addend := -4},{offset := 16, code := 4, symbol := 1, addend := -4},{offset := 23, code := 20, symbol := 2, addend := -4},
  {offset := 28, code := 4, symbol := 1, addend := -4},{offset := 35, code := 21, symbol := 2, addend := 0},{offset := 42, code := 34, symbol := 2, addend := -4},{offset := 46, code := 35, symbol := 2, addend := 0},
  {offset := 51, code := 34, symbol := 3, addend := -4},{offset := 55, code := 35, symbol := 3, addend := 0}]
def text : List Nat := [0xc3,0x90,0x90,0x90, 0x66,0x48,0x8d,0x3d,0,0,0,0,0x66,0x66,0x48,0xe8,0,0,0,0, 0x48,0x8d,0x3d,0,0,0,0,0xe8,0,0,0,0, 0x48,0x8d,0x80,0,0,0,0,
  0x48,0x8d,0x05,0,0,0,0, 0xff,0x10, 0x48,0x8d,0x05,0,0,0,0, 0xff,0x10, 0xc3, 0x90,0x90,0x90,0x90,0x90,0x90]
def code : Contribution := ⟨1,".text",1,6,16,64,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def storage : Contribution := ⟨2,".tbss",8,0x403,8,8,0,0,.empty,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code,storage],
                            symbols := #[default,⟨"__tls_get_addr",0,2,0,.inside 1,0,1,0⟩,⟨"x",0,6,0,.inside 2,0,8,0⟩,⟨"_TLS_MODULE_BASE_",0,6,0,.undefined,0,0,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none,none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩,⟨0,storage⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := (({} : Std.HashMap Section Nat).insert (0,1) 0x4000b0).insert (0,2) 0x4000f0}
def case (f : File) : Case := ⟨program,places,f⟩

theorem place_f : program.link.place (program.link.key 0 1) = .inside 0 1 0 := by decide +kernel
theorem place_x : program.link.place (program.link.key 0 2) = .inside 0 2 0 := by decide +kernel
theorem dynamic_f : program.plan.dynamic (program.link.key 0 1) = false := by decide +kernel
theorem dynamic_x : program.plan.dynamic (program.link.key 0 2) = false := by decide +kernel
theorem kind_f : program.plan.kind (program.link.key 0 1) = 2 := by decide +kernel
theorem kind_x : program.plan.kind (program.link.key 0 2) = 6 := by decide +kernel

/-- A symbol at the start of a section stands where the section does. -/
theorem stands {f : File} {n s a k : Nat} (b : Int) (exact_ : Bool) (place : program.link.place (program.link.key 0 n) = .inside 0 s 0) (dynamic : program.plan.dynamic (program.link.key 0 n) = false)
    (kind : program.plan.kind (program.link.key 0 n) = k) (other : k ≠ 10) (single : Case.mergeable (program.link.source.files[0]!.sections[s]!) = false) (home : places.base[((0,s) : Section)]? = some a) :
    (case f).stands ((case f).link.key 0 n) a b exact_ = true := by
  have dyn : (case f).dynamic ((case f).link.key 0 n) = false := by
    unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 n) = false from dynamic]; rfl
  have direct : (case f).indirect ((case f).link.key 0 n) = false := by
    unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 n) = k from kind]; simp [other]
  unfold Case.stands
  rw [show (case f).place ((case f).link.key 0 n) = .inside 0 s 0 from place]
  simp only [dyn,direct,Bool.false_eq_true,ite_false]
  rw [ite_eq_right (show ¬Case.mergeable ((case f).link.source.files[0]!.sections[s]!) = true by
    change ¬Case.mergeable (program.link.source.files[0]!.sections[s]!) = true; rw [single]; decide)]
  unfold Case.home
  rw [show (case f).places.base[((0,s) : Section)]? = some a from home]
  simp

theorem stands_f (f : File) (b : Int) (exact_ : Bool) : (case f).stands ((case f).link.key 0 1) 0x4000b0 b exact_ = true :=
  stands b exact_ place_f dynamic_f kind_f (by decide) (by decide +kernel) (by unfold places; rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert]; rfl)
theorem stands_x (f : File) (b : Int) : (case f).stands ((case f).link.key 0 2) 0x4000f0 b true = true :=
  stands b true place_x dynamic_x kind_x (by decide) (by decide +kernel) (by simp [places])

/-- The layout has both symbols at the start of their sections. -/
theorem here (f : File) : FieldPlaces.Here (case f) ((case f).link.key 0 1) 0x4000b0 ∧ FieldPlaces.Here (case f) ((case f).link.key 0 2) 0x4000f0 := by
  have make {n s a k : Nat} (place : program.link.place (program.link.key 0 n) = .inside 0 s 0) (dynamic : program.plan.dynamic (program.link.key 0 n) = false)
      (kind : program.plan.kind (program.link.key 0 n) = k) (other : k ≠ 10) (single : Case.mergeable (program.link.source.files[0]!.sections[s]!) = false) (home : places.base[((0,s) : Section)]? = some a) :
      FieldPlaces.Here (case f) ((case f).link.key 0 n) (a+0) := by
    refine .inside ?_ ?_ place single home
    · unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 n) = false from dynamic]; rfl
    · unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 n) = k from kind]; simp [other]
  exact ⟨make place_f dynamic_f kind_f (by decide) (by decide +kernel) (by unfold places; rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert]; rfl),
    make place_x dynamic_x kind_x (by decide) (by decide +kernel) (by simp [places])⟩

theorem data (f : File) : (case f).data 0 = code := by
  unfold Case.data
  change (if (!code.code) = true then code else if (code.size == code.size && code.name == code.name) = true then code else code) = code
  simp

/-- What the layout says about the section, and the file about its bytes. -/
structure There (c : Case) : Prop where
  placed : SectionMeans.Placed c code 0x4000b0 176
  constant : c.constant 0x4000b0 64 5 = true
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (176+q) = loaded[q]
  kind : c.view.kind = 2
  writes : c.view.writes c.bytes = []
  /-- The distance of `x` from the thread pointer. -/
  owns : c.owns (c.link.key 0 2) ((c.block.2 : Int)-8) 0 = true
  template : c.view.template = some (0x4000f0,0,8,8)
  machine : c.view.machine = .x86
  entries : c.view.entries = []
  named : c.label (c.link.key 0 1) = "__tls_get_addr" ∧ c.label (c.link.key 0 2) = "x" ∧ c.label (c.link.key 0 3) = Case.moduleBase

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨near,allows⟩,writes⟩,kind⟩,closed⟩,template⟩,more⟩,machine⟩,entries⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have writes : (case f).view.writes (case f).bytes = [] := by rw [bytes_]; exact writes
  have free : (case f).writable 0x4000b0 64 = false := by rw [Case.writable_plain (case f) rfl]; exact closed
  refine {
    placed := {aligned := by decide, stored := by decide, near := by unfold Case.near; rw [bytes_]; exact near, noted := rfl, threaded := nofun, allows := allows, closed := .inr (.inl free)}
    constant := ?_, bytes := by rw [bytes_]; decide +kernel, kind := kind, writes := writes, owns := ?_, template := template, machine := machine, entries := entries, named := ⟨(by decide +kernel : program.link.name (program.link.key 0 1) = "__tls_get_addr"),(by decide +kernel : program.link.name (program.link.key 0 2) = "x"),(by decide +kernel : program.link.name (program.link.key 0 3) = "_TLS_MODULE_BASE_")⟩ }
  · unfold Case.constant
    rw [free,show (case f).view.allows 5 0x4000b0 64 = true from allows]
    simp only [Bool.not_false,Bool.true_and]
    unfold File.still
    rw [show (case f).file.view.writes (case f).file.bytes = [] from writes]
    rfl
  · unfold Case.owns
    rw [show (case f).place ((case f).link.key 0 2) = .inside 0 2 0 from place_x]
    have template' : (case f).view.template = some (0x4000f0,0,8,8) := template
    unfold Case.block
    rw [template']
    exact stands_x f 0

end AccessProgram
