import GotProgram
import SectionMeans
import GotWords

/-! A static program whose code uses two words of the GOT, one with the address of the function `f` and one with the distance of the thread-local variable `x` from the thread pointer.
A third instruction has that distance itself, and a call through a descriptor of `x` stays, too. No linker has to keep the uses of the GOT here, but the claim lets it. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace SlotsProgram

/-- `f: ret`, at offset 4 `mov 0x4000d0(%rip), %rax`, `mov 0x4000d8(%rip), %rax`, `mov $-8, %rcx`, `call *(%rax)`, `ret`. -/
def loaded : List Nat := [0xc3,0x90,0x90,0x90, 0x48,0x8b,0x05,21,0,0,0, 0x48,0x8b,0x05,22,0,0,0, 0x48,0xc7,0xc1,0xf8,0xff,0xff,0xff, 0xff,0x10, 0xc3, 0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0, 2,0,62,0,1,0,0,0,0xb4,0,0x40,0,0,0,0,0, 64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,64,0,56,0,2,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0, 0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0, 224,0,0,0,0,0,0,0,224,0,0,0,0,0,0,0, 0,0x10,0,0,0,0,0,0,
  7,0,0,0,4,0,0,0,224,0,0,0,0,0,0,0, 224,0,0x40,0,0,0,0,0,224,0,0x40,0,0,0,0,0, 0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0, 8,0,0,0,0,0,0,0]++loaded++[0xb0,0,0x40,0,0,0,0,0, 0xf8,0xff,0xff,0xff,0xff,0xff,0xff,0xff]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.offset bytes 0x4000b0 32 == some 176 && v.allows 5 0x4000b0 32 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x4000b0+32 && 0x4000b0 < s.vaddr+s.memsz) && v.template == some (0x4000e0,0,8,8) &&
  v.offset bytes 0x4000d0 8 == some 208 && v.offset bytes 0x4000d8 8 == some 216 && v.entries == [] && v.machine == .x86

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := GotProgram.opened (by decide +kernel)

def relocations : Array Reloc := #[{offset := 7, code := 42, symbol := 1, addend := -4},{offset := 14, code := 22, symbol := 2, addend := -4},{offset := 21, code := 23, symbol := 2, addend := 0},{offset := 25, code := 35, symbol := 2, addend := 0}]
def text : List Nat := [0xc3,0x90,0x90,0x90, 0x48,0x8b,0x05,0,0,0,0, 0x48,0x8b,0x05,0,0,0,0, 0x48,0xc7,0xc1,0,0,0,0, 0xff,0x10, 0xc3, 0x90,0x90,0x90,0x90]
def code : Contribution := ⟨1,".text",1,6,16,32,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def storage : Contribution := ⟨2,".tbss",8,0x403,8,8,0,0,.empty,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code,storage],
                            symbols := #[default,⟨"f",0,2,0,.inside 1,0,1,0⟩,⟨"x",0,6,0,.inside 2,0,8,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩,⟨0,storage⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := (({} : Std.HashMap Section Nat).insert (0,1) 0x4000b0).insert (0,2) 0x4000e0}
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
theorem stands_x (f : File) (b : Int) : (case f).stands ((case f).link.key 0 2) 0x4000e0 b true = true :=
  stands b true place_x dynamic_x kind_x (by decide) (by decide +kernel) (by simp [places])

theorem data (f : File) : (case f).data 0 = code := by
  unfold Case.data
  change (if (!code.code) = true then code else if (code.size == code.size && code.name == code.name) = true then code else code) = code
  simp

/-- What the file has. -/
structure There (c : Case) : Prop where
  near : c.near 0x4000b0 32 = some 176
  table : c.near 0x4000d0 8 = some 208
  still : ∀ a n, c.file.still a n = true
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (176+q) = loaded[q]
  template : c.view.template = some (0x4000e0,0,8,8)
  address : Spots.holds c .address (c.link.key 0 1) 0x4000d0 = true
  distance : Spots.holds c .threadOffset (c.link.key 0 2) 0x4000d8 = true

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨near,allows⟩,writes⟩,kind⟩,closed⟩,template⟩,one⟩,two⟩,entries⟩,machine⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have still : ∀ a n, (case f).file.still a n = true := fun a n => by
    unfold File.still
    rw [show (case f).file.view.writes (case f).file.bytes = [] by rw [show (case f).file.bytes = bytes from own]; exact writes]
    rfl
  have stays : ∀ {a p n}, f.view.offset bytes a 8 = some p → Relr.Elf.number bytes p 8 = n → GotWords.Stays (case f) a n := fun {a p n} at_ is =>
    { free := by rw [show (case f).view.sites = _ from f.read.sites,show f.view.entries = [] from entries]; simp
      number := by unfold Case.number Case.near; rw [bytes_,show (case f).view.offset bytes a 8 = some p from at_,Option.map_some,is], still := still a 8 }
  have one' : (case f).view.word (case f).bytes 0x4000d0 = some (.fixed 0x4000b0) := GotWords.word_stays machine (stays one (by decide +kernel))
  have two' : (case f).view.word (case f).bytes 0x4000d8 = some (.fixed (2^64-8)) := GotWords.word_stays machine (stays two (by decide +kernel))
  have template' : (case f).view.template = some (0x4000e0,0,8,8) := template
  refine { near := by unfold Case.near; rw [bytes_]; exact near, table := by unfold Case.near; rw [bytes_]; exact one, still := still, bytes := by rw [bytes_]; decide +kernel, template := template', address := ?_, distance := ?_ }
  · change (case f).points 0x4000d0 _ 0 = true
    unfold Case.points
    rw [one',show (case f).place ((case f).link.key 0 1) = .inside 0 1 0 from place_f]
    simp only [still,Bool.true_and,show (((0x4000b0 : Nat) : Int)-0) % 2^64 = 0x4000b0 by decide,show (case f).view.kind = 2 from kind]
    rw [show (0x4000b0 : Int).toNat = 0x4000b0 from rfl,stands_f f 0 true]
    rfl
  · change (case f).initial 0x4000d8 _ 0 = true
    have shared : (case f).shared = false := rfl
    unfold Case.initial Case.distance
    rw [two']
    simp only [shared,still,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false,Option.any_some]
    unfold Case.owns Case.block
    rw [show (case f).place ((case f).link.key 0 2) = .inside 0 2 0 from place_x,template']
    exact stands_x f 0

end SlotsProgram
