import GotWords
import CoreLinkSplit

/-! A shared library with all that the theorems of `GotFilled` ask for. It has 536 bytes. The variable `t` is 8 bytes behind the start of its thread-local block. The GOT starts at 0x11e8 with
the distance of `t` from the thread pointer, which the loader writes, and goes on with a pair for `t`: the loader writes the module, and the linker the place in the block. The last word
has the address of the number `x` at 0x1208. The packed table lists it, so the loader adds the place of the library. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
namespace GotLibrary
open private parse from SystemLinkAudit

/-! ## Reading a small file -/

/-- The kernel reads the file. Only the order of the places that the loader writes is left. -/
theorem opened {b : ByteArray} {startup : Option (Nat × Nat)} {facts : View → Bool} {ws : List (Nat × Nat)}
    (reads : (match parse b .x86 startup with
      | .error _ => false
      | .ok w => w.writes b == ws && (Relr.Mapping.layoutOk w.segments b.size && w.machine == .x86) && facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true)
    (order : ∀ w : View, w.writes b = ws → Compare.ordered (w.spans b) = true) : ∃ f, File.open b startup = .ok f ∧ f.bytes = b ∧ facts f.view = true := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse b .x86 startup = .ok w ∧ w.writes b = ws ∧ (Relr.Mapping.layoutOk w.segments b.size && w.machine == .x86) = true ∧
      facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at reads
    · cases reads
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at reads
      exact ⟨w,ok,reads.1.1,by simp [reads.1.2],reads.2⟩
  have read : View.read b .x86 startup = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order w writes]; rfl⟩
  cases h : File.open b startup with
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

def data (index : Nat) (title : String) (flags first : Nat) : Contribution := ⟨index,title,1,flags,8,8,0,0,⟨#[first.toUInt8,0,0,0,0,0,0,0]⟩,#[]⟩

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,
  0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,24,2,0,0,0,0,0,0,24,2,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,56,1,0,0,0,0,0,0,56,17,0,0,0,0,0,0,56,17,0,0,0,0,0,0,160,0,
  0,0,0,0,0,0,160,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,216,1,0,0,0,0,0,0,216,17,0,0,0,0,0,0,216,17,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,8,0,0,0,0,0,
  0,0,232,17,0,0,0,0,0,0,18,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,240,17,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,5,0,0,0,0,0,0,0,48,17,0,0,0,0,0,0,6,0,0,0,0,0,0,0,24,17,0,0,0,0,0,0,10,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,232,16,0,0,0,0,0,0,8,0,0,0,0,0,0,0,48,0,
  0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,16,18,0,0,0,0,0,0,35,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,8,18,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-! ## The library -/

def thread : Contribution := {data 1 ".tdata" 0x403 0 with size := 16}
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,thread,data 2 ".data" 3 5], symbols := #[default,⟨"t",1,6,2,.inside 1,8,8,0⟩,⟨"x",1,1,2,.inside 2,0,8,0⟩],
                            comdats := [], groups := [], features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,some 0,some 1]],
                            globals := #[{«name» := "t", owner := .regular 0 1, visibility := 2},{«name» := "x", owner := .regular 0 2, visibility := 2}], libraries := #[]}
def program : Selection := {options := {(default : Options) with kind := .shared}, atoms := #[⟨0,thread⟩,⟨0,data 2 ".data" 3 5⟩], link := ⟨resolved,#[2]⟩}
def places : Places := {count := 1, base := (({} : Std.HashMap Section Nat).insert (0,1) 0x11d8).insert (0,2) 0x1208}
def case (f : File) : Case := ⟨program,places,f⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  v.machine == .x86 && v.entries == [⟨0x1200,8,0,0x1208⟩,⟨0x11e8,18,0,8⟩,⟨0x11f0,16,0,0⟩] && v.writes bytes == [(0x1200,8),(0x11e8,8),(0x11f0,8)] && v.template == some (0x11d8,16,16,8) && v.offset bytes 0x11f8 8 == some 504 &&
    v.offset bytes 0x1200 8 == some 512 && v.kind == 3 && (match Relr.Elf.table bytes v.segments v.tags 36 35 37 8 with
      | .ok t => Relr.readIncremental (Relr.Elf.payload bytes t) == some [0x1200]
      | .error _ => false)

theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true :=
  opened (ws := [(0x1200,8),(0x11e8,8),(0x11f0,8)]) (by decide +kernel) fun w is => by
    have : w.spans bytes = #[(0x11e8,8),(0x11f0,8),(0x1200,8)] := by unfold View.spans; rw [is]; simp [List.mergeSort]
    rw [this]; decide

theorem reads {f : File} (all : facts f.view = true) : (case f).view.machine = .x86 ∧ (case f).view.entries = [⟨0x1200,8,0,0x1208⟩,⟨0x11e8,18,0,8⟩,⟨0x11f0,16,0,0⟩] ∧ (case f).view.template = some (0x11d8,16,16,8) ∧
    (case f).view.offset bytes 0x1200 8 = some 512 ∧ (match Relr.Elf.table bytes f.view.segments f.view.tags 36 35 37 8 with
      | .ok t => Relr.readIncremental (Relr.Elf.payload bytes t) == some [0x1200]
      | .error _ => false) = true := by
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨machine,entries⟩,_⟩,block⟩,_⟩,word⟩,_⟩,table⟩ := all
  exact ⟨machine,entries,block,word,table⟩

/-- What the loader writes. -/
theorem listed {f : File} (all : facts f.view = true) {a code addend : Nat} (mem : (⟨a,code,0,addend⟩ : Entry) ∈ [(⟨0x1200,8,0,0x1208⟩ : Entry),⟨0x11e8,18,0,8⟩,⟨0x11f0,16,0,0⟩]) :
    GotWords.By (case f) a code 0 addend := by
  obtain ⟨machine,entries,_⟩ := reads all
  refine GotWords.row_listed (c := case f) (e := ⟨a,code,0,addend⟩) machine (by rw [show (case f).view.entries = _ from entries]; exact mem) fun x other _ => ?_
  rw [show (case f).view.entries = _ from entries] at other
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl | rfl | rfl <;> decide

/-- The place of `t` in its block, which the linker writes. -/
theorem stays {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : GotWords.Stays (case f) 0x11f8 8 := by
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨_,entries⟩,writes⟩,_⟩,place_⟩,_⟩,_⟩,_⟩ := all
  refine ⟨GotWords.unlisted (c := case f) ?_,?_,?_⟩
  · rw [show (case f).view.entries = _ from entries]; decide
  · unfold Case.number Case.near
    rw [show (case f).bytes = bytes from own,show (case f).view.offset bytes 0x11f8 8 = _ from place_]
    decide +kernel
  · unfold File.still
    rw [show (case f).file.bytes = bytes from own,show (case f).file.view.writes bytes = _ from writes]
    decide

/-- Where `t` and `x` are. -/
theorem stands {f : File} {k n o a : Nat} (is : (k,n,o,a) ∈ [(0,1,8,0x11e0),(1,2,0,0x1208)]) : (case f).stands k a 0 true = true := by
  have fixed : ∀ x ∈ [(0,1,8,0x11e0),(1,2,0,0x1208)], program.link.place x.1 = .inside 0 x.2.1 x.2.2.1 ∧ program.plan.dynamic x.1 = false ∧ program.plan.kind x.1 ≠ 10 ∧
      Case.mergeable resolved.files[0]!.sections[x.2.1]! = false := by decide +kernel
  obtain ⟨place,still,plain,whole⟩ := fixed _ is
  have home : (case f).home (0,n) o = some a := by
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at is
    rcases is with ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ <;> simp [Case.home,case,places,Std.HashMap.getElem_insert]
  unfold Case.stands Case.dynamic Case.indirect
  rw [show (case f).place k = _ from place,show (case f).plan.dynamic k = false from still]
  simp only [show (case f).link.source.files[0]! = resolved.files[0]! from rfl,whole,home,show ((case f).plan.kind k == 10) = false from beq_eq_false_iff_ne.mpr plain]
  simp

end GotLibrary
