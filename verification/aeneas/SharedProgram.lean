import SectionMeans
import FieldPlaces
import GotWords

/-! A shared library that asks the loader for the place of its thread-local variable `x`: by `x`'s own pair of words (general dynamic), by the pair of the library and an offset (local dynamic), and by a descriptor.
Then it asks for the descriptor of its whole block, and takes the address of its function. The linker leaves all of this as it is, and the loader fills the words. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace SharedProgram

/-- `__tls_get_addr: ret`; `lea x@TLSGD(%rip), %rdi`, its call; `lea x@TLSLD(%rip), %rdi`, its call, `lea x@DTPOFF(%rax), %rax`; `lea x@TLSDESC(%rip), %rax`, `call *(%rax)`; the same for
`_TLS_MODULE_BASE_`; `lea __tls_get_addr(%rip), %rax`; `ret`. -/
def loaded : List Nat := [0xc3,0x90,0x90,0x90,0x66,0x48,0x8d,0x3d,0xc4,0x10,0,0,0x66,0x66,0x48,0xe8,0xec,0xff,0xff,0xff,0x48,0x8d,0x3d,0xa5,0x10,0,0,0xe8,0xe0,0xff,0xff,0xff,0x48,0x8d,0x80,0,0,0,0,0x48,0x8d,5,0xb2,0x10,0,0,0xff,0x10,0x48,0x8d,5,0xa9,0x10,0,0,0xff,0x10,0x48,0x8d,5,0xc0,0xff,0xff,0xff,0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def text : List Nat := [0xc3,0x90,0x90,0x90,0x66,0x48,0x8d,0x3d,0,0,0,0,0x66,0x66,0x48,0xe8,0,0,0,0,0x48,0x8d,0x3d,0,0,0,0,0xe8,0,0,0,0,0x48,0x8d,0x80,0,0,0,0,0x48,0x8d,5,0,0,0,0,0xff,0x10,0x48,0x8d,5,0,0,0,0,0xff,0x10,0x48,0x8d,5,0,0,0,0,0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,4,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,224,1,0,0,0,0,0,0,224,1,0,0,0,0,0,0,0,16,0,0,0,0,0,0,1,0,0,0,6,0,0,0,
  224,1,0,0,0,0,0,0,224,17,0,0,0,0,0,0,224,17,0,0,0,0,0,0,160,0,0,0,0,0,0,0,160,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,224,1,0,0,0,0,0,0,
  224,17,0,0,0,0,0,0,224,17,0,0,0,0,0,0,112,0,0,0,0,0,0,0,112,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,224,1,0,0,0,0,0,0,224,17,0,0,0,0,0,0,
  224,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  80,18,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,18,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,18,0,0,0,0,0,0,36,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195,144,144,144,102,72,141,61,196,16,0,0,102,102,72,232,236,255,255,255,72,141,61,165,16,0,0,232,224,255,255,255,72,141,128,0,0,0,0,72,141,5,178,16,0,0,255,16,
  72,141,5,169,16,0,0,255,16,72,141,5,192,255,255,255,195,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,5,0,0,0,0,0,0,0,56,1,0,0,0,0,0,0,6,0,0,0,0,0,0,0,32,1,0,0,0,0,0,0,
  10,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,64,1,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.machine == .x86 && v.entries == [⟨0x1250,16,0,0⟩,⟨0x1260,16,0,0⟩,⟨0x1270,36,0,0⟩] && v.offset bytes 0x190 80 == some 400 && v.allows 5 0x190 80 && v.writes bytes == [(0x1250,8),(0x1260,8),(0x1270,16)] && v.kind == 3 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x190+80 && 0x190 < s.vaddr+s.memsz) && v.template == some (0x11e0,0,8,8) && v.offset bytes 0x1250 48 == some 592

/-- The kernel reads the file, whose loader fills three pairs of words. -/
theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := by
  have reads : (match parse bytes .x86 none with
      | .error _ => false
      | .ok w => w.writes bytes == [(0x1250,8),(0x1260,8),(0x1270,16)] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) && facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 none = .ok w ∧ w.writes bytes = [(0x1250,8),(0x1260,8),(0x1270,16)] ∧ (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧
      facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at reads
    · cases reads
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at reads
      exact ⟨w,ok,reads.1.1,by simp [reads.1.2],reads.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[(0x1250,8),(0x1260,8),(0x1270,16)] := by unfold View.spans; rw [writes,List.mergeSort_of_pairwise (by decide)]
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

def relocations : Array Reloc := #[{offset := 8, code := 19, symbol := 2, addend := -4},{offset := 16, code := 4, symbol := 1, addend := -4},{offset := 23, code := 20, symbol := 2, addend := -4},
  {offset := 28, code := 4, symbol := 1, addend := -4},{offset := 35, code := 21, symbol := 2, addend := 0},{offset := 42, code := 34, symbol := 2, addend := -4},{offset := 46, code := 35, symbol := 2, addend := 0},
  {offset := 51, code := 34, symbol := 3, addend := -4},{offset := 55, code := 35, symbol := 3, addend := 0},{offset := 60, code := 2, symbol := 1, addend := -4}]
def code : Contribution := ⟨1,".text",1,6,16,80,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def storage : Contribution := ⟨2,".tbss",8,0x403,8,8,0,0,.empty,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code,storage],
                            symbols := #[default,⟨"__tls_get_addr",0,2,0,.inside 1,0,1,0⟩,⟨"x",0,6,0,.inside 2,0,8,0⟩,⟨"_TLS_MODULE_BASE_",0,6,0,.undefined,0,0,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,none,none,none]], globals := #[], libraries := #[]}
def program : Selection := {options := {(default : Options) with kind := .shared}, atoms := #[⟨0,code⟩,⟨0,storage⟩], link := ⟨resolved,#[0]⟩}
def places : Places := {base := (({} : Std.HashMap Section Nat).insert (0,1) 0x190).insert (0,2) 0x11e0}
def case (f : File) : Case := ⟨program,places,f⟩

theorem place_f : program.link.place (program.link.key 0 1) = .inside 0 1 0 := by decide +kernel
theorem place_x : program.link.place (program.link.key 0 2) = .inside 0 2 0 := by decide +kernel
theorem dynamic_f : program.plan.dynamic (program.link.key 0 1) = false := by decide +kernel
theorem dynamic_x : program.plan.dynamic (program.link.key 0 2) = false := by decide +kernel
theorem kind_f : program.plan.kind (program.link.key 0 1) = 2 := by decide +kernel
theorem kind_x : program.plan.kind (program.link.key 0 2) = 6 := by decide +kernel

/-- The layout has both symbols at the start of their sections. -/
theorem here (f : File) : FieldPlaces.Here (case f) ((case f).link.key 0 1) 0x190 ∧ FieldPlaces.Here (case f) ((case f).link.key 0 2) 0x11e0 := by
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

/-- What the layout says about the section, and the file about its bytes and its loader. -/
structure There (c : Case) : Prop where
  placed : SectionMeans.Placed c code 0x190 400
  constant : c.constant 0x190 80 5 = true
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (400+q) = loaded[q]
  kind : c.view.kind = 3
  machine : c.view.machine = .x86
  entries : c.view.entries = [⟨0x1250,16,0,0⟩,⟨0x1260,16,0,0⟩,⟨0x1270,36,0,0⟩]
  writes : c.view.writes c.bytes = [(0x1250,8),(0x1260,8),(0x1270,16)]
  template : c.view.template = some (0x11e0,0,8,8)
  named : c.label (c.link.key 0 1) = "__tls_get_addr" ∧ c.label (c.link.key 0 2) = "x" ∧ c.label (c.link.key 0 3) = Case.moduleBase
  /-- A call of the function can go to its address. -/
  reaches : c.reaches (c.link.key 0 1) 0x190 = true
  /-- The words of the GOT are for `x`, for the library, and for both descriptors. -/
  general : Spots.holds c .general (c.link.key 0 2) 0x1260 = true
  module : ∀ k, Spots.holds c .module k 0x1250 = true
  descriptor : Spots.holds c .descriptor (c.link.key 0 2) 0x1270 = true ∧ Spots.holds c .descriptor (c.link.key 0 3) 0x1270 = true
  site : c.view.sites[0x1270]? = some ⟨0x1270,36,0,0⟩

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨machine,entries⟩,near⟩,allows⟩,writes⟩,kind⟩,closed⟩,template⟩,near'⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have writes_ : (case f).view.writes (case f).bytes = [(0x1250,8),(0x1260,8),(0x1270,16)] := by rw [bytes_]; exact writes
  have free : (case f).writable 0x190 80 = false := by rw [Case.writable_plain (case f) rfl]; exact closed
  have still (a n : Nat) (apart : a+n ≤ 0x1250 ∨ 0x1258 ≤ a ∧ a+n ≤ 0x1260 ∨ 0x1268 ≤ a ∧ a+n ≤ 0x1270) : (case f).file.still a n = true := by
    unfold File.still
    rw [show (case f).file.view.writes (case f).file.bytes = _ from writes_]
    simp; omega
  have by_ {a code : Nat} (mem : (⟨a,code,0,0⟩ : Entry) ∈ [(⟨0x1250,16,0,0⟩ : Entry),⟨0x1260,16,0,0⟩,⟨0x1270,36,0,0⟩]) : GotWords.By (case f) a code 0 0 := by
    refine GotWords.row_listed (c := case f) (e := ⟨a,code,0,0⟩) machine (by rw [show (case f).view.entries = _ from entries]; exact mem) fun x other _ => ?_
    rw [show (case f).view.entries = _ from entries] at other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl | rfl <;> decide
  have part (k : Nat) (fits : k+8 ≤ 48) : (case f).near (0x1250+k) 8 = some (592+k) := by
    unfold Case.near View.offset
    exact Relr.Mapping.mapRange_subrange (case f).file.read.layout (by rw [show (case f).file.bytes = bytes from own]; exact near') k 8 (by omega) fits
  have zero (k : Nat) (which : k = 8 ∨ k = 24) : GotWords.Stays (case f) (0x1250+k) 0 := by
    refine ⟨GotWords.unlisted fun e mem => ?_,?_,still _ _ (by omega)⟩
    · rw [show (case f).view.entries = _ from entries] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> dsimp only <;> omega
    · unfold Case.number
      rw [part k (by omega),Option.map_some,bytes_]
      rcases which with rfl | rfl <;> decide +kernel
  have owns : (case f).owns ((case f).link.key 0 2) (((case f).block.1 : Int)+(0 : Nat)) 0 = true := by
    unfold Case.owns
    rw [show (case f).place ((case f).link.key 0 2) = .inside 0 2 0 from place_x]
    have template' : (case f).view.template = some (0x11e0,0,8,8) := template
    unfold Case.block
    rw [template']
    exact (here f).2.stands 0 true
  have named : (case f).label ((case f).link.key 0 3) = Case.moduleBase := (by decide +kernel : program.link.name (program.link.key 0 3) = Case.moduleBase)
  refine {
    placed := {aligned := by decide, stored := by decide, near := by unfold Case.near; rw [bytes_]; exact near, noted := rfl, threaded := nofun, allows := allows, closed := .inr (.inl free)}
    constant := ?_, bytes := by rw [bytes_]; decide +kernel, kind := kind, machine := machine, entries := entries, writes := writes_, template := template
    named := ⟨(by decide +kernel : program.link.name (program.link.key 0 1) = "__tls_get_addr"),(by decide +kernel : program.link.name (program.link.key 0 2) = "x"),named⟩, reaches := ?_
    general := GotWords.general_own (c := case f) machine (.inl (by_ (by simp))) (zero 24 (.inr rfl)) owns, module := fun _ => GotWords.module_own (c := case f) machine (.inl (by_ (by simp))) (zero 8 (.inl rfl))
    descriptor := ⟨GotWords.descriptor_own (c := case f) machine (by_ (by simp)) (.inr owns),GotWords.descriptor_own (c := case f) machine (by_ (by simp)) (.inl named)⟩, site := by_ (by simp) }
  · unfold Case.constant
    rw [free,show (case f).view.allows 5 0x190 80 = true from allows,still _ _ (.inl (by decide))]; rfl
  · have dyn : (case f).dynamic ((case f).link.key 0 1) = false := by unfold Case.dynamic; rw [show (case f).plan.dynamic ((case f).link.key 0 1) = false from dynamic_f]; rfl
    unfold Case.reaches
    rw [show (case f).place ((case f).link.key 0 1) = .inside 0 1 0 from place_f]
    simp only [dyn,Bool.false_eq_true,ite_false]
    rw [show (case f).immobile ((case f).link.key 0 1) = false from FieldPlaces.mobile_inside (c := case f) place_f,(here f).1.stands 0 false]
    rfl

end SharedProgram
