import SectionMeans
import FieldPlaces
import GotWords

/-! A program that the loader can move. Its data is a word with the address of the function `f`, for which the file has a relocation, and the distance from the field behind it to `f`. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace MovedProgram

/-- `f` is at 0xe8. -/
def loaded : List Nat := [232, 0, 0, 0, 0, 0, 0, 0, 72, 239, 255, 255, 0, 0, 0, 0]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,232,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,1,0,0,0,0,0,0,40,1,0,0,0,0,0,0,0,16,0,0,0,0,0,0,1,0,0,0,6,0,0,0,
  40,1,0,0,0,0,0,0,40,17,0,0,0,0,0,0,40,17,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,40,1,0,0,0,0,0,0,
  40,17,0,0,0,0,0,0,40,17,0,0,0,0,0,0,112,0,0,0,0,0,0,0,112,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,195,144,144,144,144,144,144,144,152,17,0,0,0,0,0,0,8,0,0,0,0,0,0,0,
  232,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,32,1,0,0,0,0,0,0,6,0,0,0,0,0,0,0,
  8,1,0,0,0,0,0,0,10,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,240,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,
  24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,0,0,0,0,0,0,0,72,239,255,255,0,0,0,0]
def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.machine == .x86 && v.entries == [⟨0x1198,8,0,0xe8⟩] && v.offset bytes 0x1198 16 == some 408 && v.allows 6 0x1198 16 && v.writes bytes == [(0x1198,8)] && v.kind == 3

/-- The kernel reads the file, whose loader writes in one place. -/
theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := by
  have reads : (match parse bytes .x86 none with
      | .error _ => false
      | .ok w => w.writes bytes == [(0x1198,8)] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) && facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 none = .ok w ∧ w.writes bytes = [(0x1198,8)] ∧ (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧
      facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at reads
    · cases reads
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at reads
      exact ⟨w,ok,reads.1.1,by simp [reads.1.2],reads.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[(0x1198,8)] := by unfold View.spans; rw [writes]; simp
    rw [this]; decide
  have read : View.read bytes .x86 none = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order]; rfl⟩
  cases h : File.open bytes none with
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

def relocations : Array Reloc := #[{offset := 0, code := 1, symbol := 1, addend := 0},{offset := 8, code := 2, symbol := 1, addend := 0}]
def table : Contribution := ⟨1,".data",1,3,8,16,0,0,⟨(List.replicate 16 (0 : UInt8)).toArray⟩,relocations⟩
def code : Contribution := ⟨2,".text",1,6,8,8,0,0,⟨#[0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90]⟩,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,table,code], symbols := #[default,⟨"f",0,2,0,.inside 2,0,1,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := {(default : Options) with kind := .pie}, atoms := #[⟨0,table⟩,⟨0,code⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := (({} : Std.HashMap Section Nat).insert (0,1) 0x1198).insert (0,2) 0xe8}
def case (f : File) : Case := ⟨program,places,f⟩

theorem place_f : program.link.place (program.link.key 0 1) = .inside 0 2 0 := by decide +kernel

/-- The layout has `f` at the start of its section. -/
theorem here (f : File) : FieldPlaces.Here (case f) ((case f).link.key 0 1) 0xe8 := by
  refine .inside (off := 0) ?_ ?_ place_f (show Case.mergeable (program.link.source.files[0]!.sections[2]!) = false by decide +kernel) (by change places.base[((0,2) : Section)]? = some 0xe8; simp [places])
  · unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 1) = false from (by decide +kernel : program.plan.dynamic (program.link.key 0 1) = false)]; rfl
  · unfold Case.indirect; rw [show (case f).plan.kind ((case f).link.key 0 1) = 2 from (by decide +kernel : program.plan.kind (program.link.key 0 1) = 2)]; simp

theorem data (f : File) : (case f).data 0 = table := by
  unfold Case.data
  change (if (!table.code) = true then table else _) = table
  exact ite_eq_left rfl

/-- What the layout says about the section, and the file about its bytes. -/
structure There (c : Case) : Prop where
  placed : SectionMeans.Placed c table 0x1198 408
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (408+q) = loaded[q]
  kind : c.view.kind = 3
  machine : c.view.machine = .x86
  entries : c.view.entries = [⟨0x1198,8,0,0xe8⟩]
  writes : c.view.writes c.bytes = [(0x1198,8)]
  /-- The loader adds the place of the file to the address. -/
  word : c.view.word c.bytes 0x1198 = some (.moved 0xe8)

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨⟨⟨⟨⟨machine,entries⟩,near⟩,allows⟩,writes⟩,kind⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have by_ : GotWords.By (case f) 0x1198 8 0 0xe8 := by
    refine GotWords.row_listed (c := case f) (e := ⟨0x1198,8,0,0xe8⟩) machine (by rw [show (case f).view.entries = _ from entries]; simp) fun x other _ => ?_
    rw [show (case f).view.entries = _ from entries,List.mem_singleton] at other
    rw [other]; decide
  exact {
    placed := {aligned := by decide, stored := by decide, near := by unfold Case.near; rw [bytes_]; exact near, noted := rfl, threaded := nofun, allows := allows, closed := .inl rfl}
    bytes := by rw [bytes_]; decide +kernel, kind := kind, machine := machine, entries := entries, writes := by rw [bytes_]; exact writes
    word := (GotWords.word_by (c := case f) machine by_).trans rfl }

end MovedProgram
