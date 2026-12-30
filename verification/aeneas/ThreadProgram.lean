import GotProgram

/-! A static program with a thread-local variable `x` of eight bytes. Its code loads the distance of `x` from the thread pointer, in the input with
`mov x@GOTTPOFF(%rip), %rax`, and a linker put the number itself there: `mov $-8, %rax`. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace ThreadProgram

def loaded : List Nat := [0x48,0xc7,0xc0,0xf8,0xff,0xff,0xff,0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0, 2,0,62,0,1,0,0,0,0xb0,0,0x40,0,0,0,0,0, 64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,64,0,56,0,2,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0, 0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0, 192,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0, 0,0x10,0,0,0,0,0,0,
  7,0,0,0,4,0,0,0,192,0,0,0,0,0,0,0, 192,0,0x40,0,0,0,0,0,192,0,0x40,0,0,0,0,0, 0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0, 8,0,0,0,0,0,0,0]++loaded

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.offset bytes 0x4000b0 16 == some 176 && v.allows 5 0x4000b0 16 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x4000b0+16 && 0x4000b0 < s.vaddr+s.memsz) && v.template == some (0x4000c0,0,8,8) && (v.offset bytes 0x4000b7 0).isSome

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := GotProgram.opened (by decide +kernel)

/-- The relocation of the load. -/
def relocation : Reloc := {offset := 3, code := 22, symbol := 1, addend := -4}
def text : List Nat := [0x48,0x8b,0x05,0,0,0,0,0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def code : Contribution := ⟨1,".text",1,6,16,16,0,0,⟨(text.map UInt8.ofNat).toArray⟩,#[relocation]⟩
def storage : Contribution := ⟨2,".tbss",8,0x403,8,8,0,0,.empty,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code,storage], symbols := #[default,⟨"x",0,6,0,.inside 2,0,8,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩,⟨0,storage⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := (({} : Std.HashMap Section Nat).insert (0,1) 0x4000b0).insert (0,2) 0x4000c0}
def case (f : File) : Case := ⟨program,places,f⟩

theorem place : program.link.place (program.link.key 0 1) = .inside 0 2 0 := by decide +kernel
theorem dynamic : program.plan.dynamic (program.link.key 0 1) = false := by decide +kernel
theorem kind : program.plan.kind (program.link.key 0 1) = 6 := by decide +kernel

variable {f : File}

/-- The variable is at the start of its section. -/
theorem stands (f : File) (a : Int) : (case f).stands ((case f).link.key 0 1) 0x4000c0 a true = true := by
  have dyn : (case f).dynamic ((case f).link.key 0 1) = false := by
    unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 1) = false from dynamic]; rfl
  have direct : (case f).indirect ((case f).link.key 0 1) = false := by
    unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 1) = 6 from kind]; rfl
  unfold Case.stands
  rw [show (case f).place ((case f).link.key 0 1) = .inside 0 2 0 from place]
  simp only [dyn,direct,Bool.false_eq_true,ite_false]
  have single : ¬Case.mergeable ((case f).link.source.files[0]!.sections[2]!) = true := by
    change ¬Case.mergeable (program.link.source.files[0]!.sections[2]!) = true
    decide +kernel
  rw [ite_eq_right single]
  unfold Case.home
  rw [show (case f).places.base[((0,2) : Section)]? = some 0x4000c0 by simp [case,places]]
  rfl

/-- The code is in the file, and nothing changes it. The number in it leads from the thread pointer to the variable. -/
theorem there (own : f.bytes = bytes) (all : facts f.view = true) : Code (case f) 0x4000b0 loaded ∧ (case f).shared = false ∧
    (case f).owns ((case f).link.key 0 1) (((case f).block.2 : Int)-8) 0 = true ∧ ((case f).near 0x4000b7 0).isSome = true := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨near,allows⟩,writes⟩,-⟩,closed⟩,template⟩,more⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have template' : (case f).view.template = some (0x4000c0,0,8,8) := template
  refine ⟨GotProgram.kept (p := 176) rfl (by rw [bytes_]; exact near) allows (by rw [bytes_]; exact writes) closed (by rw [bytes_]; decide +kernel),?_,?_,by unfold Case.near; rw [bytes_]; exact more⟩
  · rfl
  · unfold Case.owns
    rw [show (case f).place ((case f).link.key 0 1) = .inside 0 2 0 from place]
    unfold Case.block
    rw [template']
    exact stands f 0

end ThreadProgram
