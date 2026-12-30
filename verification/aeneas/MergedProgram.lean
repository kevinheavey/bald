import GotProgram
import SectionMeans
import GotWords

/-! A static program with two strings in a merged section, which the linker put into another order: "yo" is before "hi" in the file, but not in the input. Its code has the distance to "yo" by a symbol
for that string, and the address of "hi" by the symbol of the section. Behind the code is a word with the address of "yo", by the symbol of the section and an addend. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
namespace MergedProgram

/-- `lea yo(%rip), %rax`, `mov $hi, %edi`, `ret`, and at offset 16 a word with the address of "yo". -/
def loaded : List Nat := [0x48,0x8d,5,0x11,0,0,0,0xbf,0xcb,0,0x40,0,0xc3,0x90,0x90,0x90,0xc8,0,0x40,0,0,0,0,0]
def text : List Nat := [0x48,0x8d,5,0,0,0,0,0xbf,0,0,0,0,0xc3,0x90,0x90,0x90,0,0,0,0,0,0,0,0]
def stored : List Nat := [0x7f,0x45,0x4c,0x46,2,1,1,0,0,0,0,0,0,0,0,0,2,0,0x3e,0,1,0,0,0,0xb0,0,0x40,0,0,0,0,0,0x40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x40,0,0x38,0,1,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0x40,0,0,0,0,0,0,0,0x40,0,0,0,0,0,0xce,0,0,0,0,0,0,0,0xce,0,0,0,0,0,0,0,0,0x10,0,0,0,0,0,0]++List.replicate 56 0++loaded++[121,111,0,104,105,0]
def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.machine == .x86 && v.entries == [] && v.offset bytes 0x4000b0 30 == some 176 && v.allows 5 0x4000b0 24 && v.writes bytes == [] && v.kind == 2 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x4000b0+30 && 0x4000b0 < s.vaddr+s.memsz) && v.allows 4 0x4000c8 3 && v.allows 4 0x4000cb 3

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := GotProgram.opened (by decide +kernel)

def relocations : Array Reloc := #[{offset := 3, code := 2, symbol := 1, addend := -4},{offset := 8, code := 10, symbol := 2, addend := 0},{offset := 16, code := 1, symbol := 2, addend := 3}]
def code : Contribution := ⟨1,".text",1,6,16,24,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def strings : Contribution := ⟨2,".rodata.str1.1",1,0x32,1,6,1,0,⟨#[104,105,0,121,111,0]⟩,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code,strings],
                            symbols := #[default,⟨".LC1",0,0,0,.inside 2,3,0,0⟩,⟨"",0,3,0,.inside 2,0,0,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,code⟩,⟨0,strings⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := ({} : Std.HashMap Section Nat).insert (0,1) 0x4000b0
                        spot := (({} : Std.HashMap (Section × Nat) Nat).insert ((0,2),0) 0x4000cb).insert ((0,2),3) 0x4000c8}
def case (f : File) : Case := ⟨program,places,f⟩

theorem data (f : File) : (case f).data 0 = code := by
  unfold Case.data
  change (if (!code.code) = true then code else if (code.size == code.size && code.name == code.name) = true then code else code) = code
  simp

/-- The file has a string of the input at `a`. -/
theorem keeps_by {c : Case} {first a p : Nat} (size : Case.stringSize strings.data first 1 = some 3) (near : c.near a 3 = some p) (constant : c.constant a 3 4 = true)
    (same : ((c.bytes.extract p (p+3)).data == (strings.data.extract first (first+3)).data) = true) : c.keeps strings first a = true := by
  unfold Case.keeps
  simp only [show max strings.stride 1 = 1 from rfl,show strings.align = 1 from rfl,show (strings.flags &&& 0x20 == 0) = false by decide,show strings.writes = false by decide,size,near,constant,Nat.mod_one,Bool.false_eq_true,ite_false,
    bne_self_eq_false,beq_self_eq_true,Bool.or_true,Bool.true_or,guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.getD_some]
  exact same

/-- What the layout says about the section and the strings, and the file about its bytes. -/
structure There (c : Case) : Prop where
  placed : SectionMeans.Placed c code 0x4000b0 176
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (176+q) = loaded[q]
  kind : c.view.kind = 2
  machine : c.view.machine = .x86
  entries : c.view.entries = []
  writes : c.view.writes c.bytes = []
  /-- The strings are where the symbols and the addends say. -/
  yo : ∀ seen, c.stands (c.link.key 0 1) 0x4000c8 0 seen = true
  hi : c.stands (c.link.key 0 2) 0x4000cb 0 true = true
  word : c.points 0x4000c0 (c.link.key 0 2) 3 = true
  /-- The program and its strings move together. -/
  moves : ∀ k, c.immobile k = false

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨machine,entries⟩,near⟩,allows⟩,writes⟩,kind⟩,closed⟩,reads⟩,reads'⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have writes_ : (case f).view.writes (case f).bytes = [] := by rw [bytes_]; exact writes
  have free : (case f).writable 0x4000b0 30 = false := by rw [Case.writable_plain (case f) rfl]; exact closed
  have still (a n : Nat) : (case f).file.still a n = true := by unfold File.still; rw [show (case f).file.view.writes (case f).file.bytes = [] from writes_]; rfl
  have part (k n : Nat) (some_ : k < 30) (fits : k+n ≤ 30) : (case f).near (0x4000b0+k) n = some (176+k) := by
    unfold Case.near View.offset
    exact Relr.Mapping.mapRange_subrange (case f).file.read.layout (by rw [show (case f).file.bytes = bytes from own]; exact near) k n some_ fits
  have fixed (k : Nat) (low : k+3 ≤ 30) (reads : (case f).view.allows 4 (0x4000b0+k) 3 = true) : (case f).constant (0x4000b0+k) 3 4 = true := by
    unfold Case.constant
    rw [Case.writable_part free (by omega) (by omega),reads,still]; rfl
  have keeps_yo : (case f).keeps strings 3 0x4000c8 = true := keeps_by (by decide +kernel) (part 24 3 (by decide) (by decide)) (fixed 24 (by decide) reads) (by rw [bytes_]; decide +kernel)
  have keeps_hi : (case f).keeps strings 0 0x4000cb = true := keeps_by (by decide +kernel) (part 27 3 (by decide) (by decide)) (fixed 27 (by decide) reads') (by rw [bytes_]; decide +kernel)
  have equal_yo : (case f).equal (0,2) strings 3 0x4000c8 = true := by
    unfold Case.equal
    simp only [show Case.entryStart strings 3 = 3 by decide +kernel,show (case f).places.spot[(((0,2) : Section),3)]? = some 0x4000c8 by simp [case,places],Nat.sub_self,Nat.sub_zero,keeps_yo,Option.some_or]
    decide
  have equal_hi : (case f).equal (0,2) strings 0 0x4000cb = true := by
    unfold Case.equal
    simp only [show Case.entryStart strings 0 = 0 by decide +kernel,show (case f).places.spot[(((0,2) : Section),0)]? = some 0x4000cb by
      change places.spot[(((0,2) : Section),0)]? = _
      unfold places; rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert]; rfl,Nat.sub_self,Nat.sub_zero,keeps_hi,Option.some_or]
    decide
  -- A symbol in the section with the strings, and what its addend means.
  have stands {n off k : Nat} (addend : Int) (seen : Bool) {q a : Nat} {addr : Nat} (place : program.link.place (program.link.key 0 n) = .inside 0 2 off) (dynamic : program.plan.dynamic (program.link.key 0 n) = false)
      (kind : program.plan.kind (program.link.key 0 n) = k) (other : k ≠ 10) (offset : (off+(if k == 3 then max 0 addend else 0)).toNat = q) (there : (((addr : Int)+(if k == 3 then max 0 addend else 0)) % 2^64).toNat = a)
      (equal : (case f).equal (0,2) strings q a = true) : (case f).stands ((case f).link.key 0 n) addr addend seen = true := by
    have dyn : (case f).dynamic ((case f).link.key 0 n) = false := by unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 n) = false from dynamic]; rfl
    have direct : (case f).indirect ((case f).link.key 0 n) = false := by unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 n) = k from kind]; simp [other]
    unfold Case.stands
    rw [show (case f).place ((case f).link.key 0 n) = .inside 0 2 off from place]
    simp only [dyn,direct,Bool.false_eq_true,ite_false,show (case f).link.source.files[0]!.sections[2]! = strings from rfl,show Case.mergeable strings = true by decide,ite_true,show (case f).plan.kind ((case f).link.key 0 n) = k from kind,offset,there,equal,Bool.true_or]
  have yo : ∀ seen, (case f).stands ((case f).link.key 0 1) 0x4000c8 0 seen = true :=
    fun seen => stands (off := 3) (k := 0) 0 seen (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) equal_yo
  have hi : (case f).stands ((case f).link.key 0 2) 0x4000cb 0 true = true :=
    stands (off := 0) (k := 3) 0 true (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) equal_hi
  have other : (case f).stands ((case f).link.key 0 2) 0x4000c5 3 true = true :=
    stands (off := 0) (k := 3) 3 true (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) equal_yo
  refine {
    placed := {aligned := by decide, stored := by decide, near := part 0 24 (by decide) (by decide), noted := rfl, threaded := nofun, allows := allows, closed := .inr (.inl (Case.writable_part free (by decide) (by decide)))}
    bytes := by rw [bytes_]; decide +kernel, kind := kind, machine := machine, entries := entries, writes := writes_, yo := yo, hi := hi, word := ?_, moves := fun k => by unfold Case.immobile; rw [show (case f).view.kind = 2 from kind]; rfl }
  have word : (case f).view.word (case f).bytes 0x4000c0 = some (.fixed 0x4000c8) :=
    GotWords.word_stays (c := case f) machine ⟨GotWords.unlisted fun e mem => (by rw [show (case f).view.entries = [] from entries] at mem; cases mem),(by unfold Case.number; rw [part 16 8 (by decide) (by decide),Option.map_some,bytes_]; decide +kernel),still _ _⟩
  unfold Case.points
  rw [word]
  simp only [still,show (((0x4000c8 : Nat) : Int)-3) % 2^64 = 0x4000c5 by decide,show (0x4000c5 : Int).toNat = 0x4000c5 from rfl,other,show (case f).place ((case f).link.key 0 2) = .inside 0 2 0 from (by decide +kernel : program.link.place (program.link.key 0 2) = .inside 0 2 0),Bool.true_and]
  rw [show (case f).view.kind = 2 from kind]; rfl

end MergedProgram
