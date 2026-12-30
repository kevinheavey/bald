import GotChanged
import CoreLinkSplit
import FileRows
import Straight

/-! A static program for which a linker replaced a load of an address from the GOT by the address itself. Its code is the function `f`, which only returns, and at offset 4
`mov f@GOTPCREL(%rip), %rax`, `ret`. The file has `mov $f, %rax` instead. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace GotProgram

def loaded : List Nat := [0xc3,0x90,0x90,0x90,0x48,0xc7,0xc0,0x78,0,0x40,0,0xc3,0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0, 2,0,62,0,1,0,0,0,0x7c,0,0x40,0,0,0,0,0, 64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0, 0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0, 136,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0, 0,0x10,0,0,0,0,0,0]++loaded

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.offset bytes 0x400078 16 == some 120 && v.allows 5 0x400078 16 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x400078+16 && 0x400078 < s.vaddr+s.memsz)

/-- What the kernel finds in the bytes of a file without pointers holds for the opened file. -/
theorem opened {bytes : ByteArray} {facts : View → Bool} (check : (match parse bytes .x86 (some (0,0)) with
      | .error _ => false
      | .ok w => w.writes bytes == [] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) &&
          facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true) :
    ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 (some (0,0)) = .ok w ∧ w.writes bytes = [] ∧
      (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧ facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at check
    · cases check
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at check
      exact ⟨w,ok,check.1.1,by simp [check.1.2],check.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[] := by unfold View.spans; rw [writes]; simp
    rw [this]; decide
  have read : View.read bytes .x86 (some (0,0)) = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order]; rfl⟩
  cases h : File.open bytes (some (0,0)) with
  | error =>
    unfold File.open at h
    split at h
    · cases h
    · rename_i e; rw [read] at e; cases e
  | ok f =>
    refine ⟨f,rfl,?_⟩
    unfold File.open at h
    split at h
    · rename_i e; rw [read] at e; cases e; cases h; exact ⟨rfl,all⟩
    · cases h

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := opened (by decide +kernel)

/-- The relocation of the load. -/
def relocation : Reloc := {offset := 7, code := 42, symbol := 1, addend := -4}
def text : List Nat := [0xc3,0x90,0x90,0x90,0x48,0x8b,0x05,0,0,0,0,0xc3,0x90,0x90,0x90,0x90]
def code : Contribution := ⟨1,".text",1,6,16,16,0,0,⟨(text.map UInt8.ofNat).toArray⟩,#[relocation]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code], symbols := #[default,⟨"f",0,2,0,.inside 1,0,1,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := ({} : Std.HashMap Section Nat).insert (0,1) 0x400078}
def case (f : File) : Case := ⟨program,places,f⟩

theorem place : program.link.place (program.link.key 0 1) = .inside 0 1 0 := by decide +kernel
theorem dynamic : program.plan.dynamic (program.link.key 0 1) = false := by decide +kernel
theorem kind : program.plan.kind (program.link.key 0 1) = 2 := by decide +kernel

variable {f : File}

/-- The symbol is at the start of the section. -/
theorem stands (f : File) : (case f).stands ((case f).link.key 0 1) 0x400078 0 true = true := by
  have dyn : (case f).dynamic ((case f).link.key 0 1) = false := by
    unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 1) = false from dynamic]; rfl
  have direct : (case f).indirect ((case f).link.key 0 1) = false := by
    unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 1) = 2 from kind]; rfl
  unfold Case.stands
  rw [show (case f).place ((case f).link.key 0 1) = .inside 0 1 0 from place]
  simp only [dyn,direct,Bool.false_eq_true,ite_false]
  have single : ¬Case.mergeable ((case f).link.source.files[0]!.sections[1]!) = true := by
    change ¬Case.mergeable (program.link.source.files[0]!.sections[1]!) = true
    decide +kernel
  rw [ite_eq_right single]
  unfold Case.home
  rw [show (case f).places.base[((0,1) : Section)]? = some 0x400078 by simp [case,places]]
  rfl

/-- Bytes from offset `p` on that a segment has at `a`, where nothing writes, are the ones of the program for good. -/
theorem kept {c : Case} {a p : Nat} {l : List Nat} (plain : c.options.script = none) (near : c.view.offset c.bytes a l.length = some p)
    (allows : c.view.allows 5 a l.length = true) (writes : c.view.writes c.bytes = [])
    (closed : (c.view.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+l.length && a < s.vaddr+s.memsz) = false)
    (are : ∀ k (lt : k < l.length), Relr.Elf.bytes c.bytes (p+k) = l[k]) : Code c a l := by
  refine ⟨⟨p,fun k n some_ fits => ?_,are⟩,fun k n some_ fits => ?_⟩
  · unfold Case.near View.offset
    exact Relr.Mapping.mapRange_subrange c.file.read.layout (n := l.length) near k n (by omega) fits
  · refine FileRows.constant_part (n := l.length) ?_ some_ fits
    unfold Case.constant
    rw [Case.writable_plain c plain]
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨⟨allows,closed⟩,?_⟩
    unfold File.still
    rw [show c.file.view.writes c.file.bytes = [] from writes]
    rfl

theorem shorter {c : Case} {a : Nat} {l : List Nat} (h : Code c a l) (n : Nat) : Code c a (l.take n) := by
  obtain ⟨⟨p,near,bytes⟩,fixed⟩ := h
  have le : (l.take n).length ≤ l.length := by simp
  exact ⟨⟨p,fun k m some_ fits => near k m some_ (by omega),fun k lt => by rw [bytes k (by omega),List.getElem_take]⟩,fun k m some_ fits => fixed k m some_ (by omega)⟩

/-- The code is in the file, and nothing changes it. -/
theorem there (own : f.bytes = bytes) (all : facts f.view = true) : Code (case f) 0x400078 loaded ∧ (case f).view.kind = 2 := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨near,allows⟩,writes⟩,kind⟩,closed⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  exact ⟨kept (p := 120) rfl (by rw [bytes_]; exact near) allows (by rw [bytes_]; exact writes) closed (by rw [bytes_]; decide +kernel),kind⟩

end GotProgram
