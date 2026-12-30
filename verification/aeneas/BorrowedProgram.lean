import SectionMeans
import FieldPlaces
import GotWords

/-! A program that uses a library: it calls the function `f` through an entry of the PLT, and loads the offset of the thread-local variable `x` from the GOT in three ways, two of which the compiler wrote as a
call and as a descriptor. The loader fills both words of the GOT when the program starts. -/
open SystemLink SystemLink.Meaning SystemLink.Stages
open private parse from SystemLinkAudit
namespace BorrowedProgram

/-- `call f@PLT`; `mov x@GOTTPOFF(%rip), %rax`; `mov %fs:0, %rax`, `add x@GOTTPOFF(%rip), %rax`; `mov x@GOTTPOFF(%rip), %rax`, a `nop` of two bytes; `ret`. -/
def loaded : List Nat := [0xe8,0xf3,0xff,0xff,0xff,0x48,0x8b,5,0x9c,0x10,0,0,0x64,0x48,0x8b,4,0x25,0,0,0,0,0x48,3,5,0x8c,0x10,0,0,0x48,0x8b,5,0x85,0x10,0,0,0x66,0x90,0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def text : List Nat := [0xe8,0,0,0,0,0x48,0x8b,5,0,0,0,0,0x66,0x48,0x8d,0x3d,0,0,0,0,0x66,0x66,0x48,0xe8,0,0,0,0,0x48,0x8d,5,0,0,0,0,0xff,0x10,0xc3,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90]
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,112,1,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,1,0,0,0,0,0,0,160,1,0,0,0,0,0,0,0,16,0,0,0,0,0,0,1,0,0,0,6,0,0,0,
  160,1,0,0,0,0,0,0,160,17,0,0,0,0,0,0,160,17,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,160,1,0,0,0,0,0,0,
  160,17,0,0,0,0,0,0,160,17,0,0,0,0,0,0,112,0,0,0,0,0,0,0,112,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  1,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,0,120,0,0,0,0,16,18,0,0,0,0,0,0,
  6,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,24,18,0,0,0,0,0,0,18,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,255,37,162,16,0,0,102,144,232,243,255,255,255,72,139,5,156,16,0,0,100,72,139,4,
  37,0,0,0,0,72,3,5,140,16,0,0,72,139,5,133,16,0,0,102,144,195,144,144,144,144,144,144,144,144,144,144,5,0,0,0,0,0,0,0,48,1,0,0,0,0,0,0,6,0,0,0,0,0,0,0,232,0,0,0,0,0,0,0,
  10,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,56,1,0,0,0,0,0,0,8,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool := v.machine == .x86 && v.entries == [⟨0x1210,6,1,0⟩,⟨0x1218,18,2,0⟩] && v.offset bytes 0x170 48 == some 368 && v.allows 5 0x170 48 && v.writes bytes == [(0x1210,8),(0x1218,8)] && v.kind == 3 &&
  !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 0x168+56 && 0x168 < s.vaddr+s.memsz) && v.offset bytes 0x168 56 == some 360 && v.allows 5 0x168 6 &&
  v.symbol bytes 1 == some ⟨[102],false,0,none,none⟩ && v.symbol bytes 2 == some ⟨[120],false,0,none,none⟩

/-- The kernel reads the file, whose loader writes in two places. -/
theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := by
  have reads : (match parse bytes .x86 none with
      | .error _ => false
      | .ok w => w.writes bytes == [(0x1210,8),(0x1218,8)] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) && facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 none = .ok w ∧ w.writes bytes = [(0x1210,8),(0x1218,8)] ∧ (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧
      facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at reads
    · cases reads
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at reads
      exact ⟨w,ok,reads.1.1,by simp [reads.1.2],reads.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[(0x1210,8),(0x1218,8)] := by unfold View.spans; rw [writes]; simp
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

def relocations : Array Reloc := #[{offset := 1, code := 4, symbol := 1, addend := -4},{offset := 8, code := 22, symbol := 2, addend := -4},{offset := 16, code := 19, symbol := 2, addend := -4},
  {offset := 24, code := 4, symbol := 3, addend := -4},{offset := 31, code := 34, symbol := 2, addend := -4},{offset := 35, code := 35, symbol := 2, addend := 0}]
def code : Contribution := ⟨1,".text",1,6,16,48,0,0,⟨(text.map UInt8.ofNat).toArray⟩,relocations⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code],
                            symbols := #[default,⟨"f",1,0,0,.undefined,0,0,0⟩,⟨"x",1,6,0,.undefined,0,0,0⟩,⟨"__tls_get_addr",0,0,0,.undefined,0,0,0⟩], comdats := [], groups := [],
                            features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def library : SharedFile := ⟨"libf.so",.x86,"libf.so",[],#[⟨"f",none,false,1,2,0,true,false,0x1000,1,false,1,false⟩,⟨"x",none,false,1,6,0,true,false,0,8,false,8,false⟩],[],[],none,0,false,[]⟩
def resolved : Resolved := {files := #[object], names := #[#[none,some 0,some 1,none]], globals := #[⟨"f",.shared 0 0,false,true,true,false,false,0,false⟩,⟨"x",.shared 0 1,false,true,true,false,false,0,false⟩],
                            libraries := #[library]}
def program : Selection := {options := {(default : Options) with kind := .pie}, atoms := #[⟨0,code⟩], link := ⟨resolved,#[2]⟩}
def places : Places := {count := 2, base := ({} : Std.HashMap Section Nat).insert (0,1) 0x170}
def case (f : File) : Case := ⟨program,places,f⟩

theorem keys : program.link.key 0 1 = 0 ∧ program.link.key 0 2 = 1 := by decide +kernel
theorem places_ : program.link.place 0 = .shared 0 0 ∧ program.link.place 1 = .shared 0 1 ∧ program.link.place (program.link.key 0 3) = .missing := by decide +kernel
theorem loaded_ : program.plan.dynamic 0 = true ∧ program.plan.dynamic 1 = true ∧ program.plan.dynamic (program.link.key 0 3) = false := by decide +kernel
theorem kinds : program.plan.kind 0 = 2 ∧ program.plan.kind 1 = 6 := by decide +kernel

theorem data (f : File) : (case f).data 0 = code := by
  unfold Case.data
  change (if (!code.code) = true then code else if (code.size == code.size && code.name == code.name) = true then code else code) = code
  simp

theorem name_f : splitVersion "f" = ("f",none) := by
  have : "f".splitOn "@" = ["f"] := by
    unfold String.splitOn
    rw [ite_eq_right (by decide),String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide),String.splitOnAux,ite_eq_left (by decide)]
    decide +kernel
  simp [splitVersion,this]
theorem name_x : splitVersion "x" = ("x",none) := by
  have : "x".splitOn "@" = ["x"] := by
    unfold String.splitOn
    rw [ite_eq_right (by decide),String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide),String.splitOnAux,ite_eq_left (by decide)]
    decide +kernel
  simp [splitVersion,this]

/-- What the layout says about the section, and the file about its bytes and its loader. -/
structure There (c : Case) : Prop where
  placed : SectionMeans.Placed c code 0x170 368
  constant : c.constant 0x170 48 5 = true
  bytes : ∀ q (h : q < loaded.length), Relr.Elf.bytes c.bytes (368+q) = loaded[q]
  kind : c.view.kind = 3
  machine : c.view.machine = .x86
  entries : c.view.entries = [⟨0x1210,6,1,0⟩,⟨0x1218,18,2,0⟩]
  writes : c.view.writes c.bytes = [(0x1210,8),(0x1218,8)]
  /-- The entry of the PLT runs `f`. -/
  calls : c.dynamic 0 = true ∧ c.calls 0x168 0 false = true
  /-- The other word gets the offset of `x`. -/
  offset : Spots.holds c .threadOffset 1 0x1218 = true

theorem there {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : There (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨machine,entries⟩,near⟩,allows⟩,writes⟩,kind⟩,closed⟩,near'⟩,allows'⟩,one⟩,two⟩ := all
  have bytes_ : (case f).bytes = bytes := own
  have writes_ : (case f).view.writes (case f).bytes = [(0x1210,8),(0x1218,8)] := by rw [bytes_]; exact writes
  have free : (case f).writable 0x168 56 = false := by rw [Case.writable_plain (case f) rfl]; exact closed
  have still (a n : Nat) (low : a+n ≤ 0x1210) : (case f).file.still a n = true := by
    unfold File.still
    rw [show (case f).file.view.writes (case f).file.bytes = _ from writes_]
    simp; omega
  have by_ {a code row : Nat} (mem : (⟨a,code,row,0⟩ : Entry) ∈ [(⟨0x1210,6,1,0⟩ : Entry),⟨0x1218,18,2,0⟩]) : GotWords.By (case f) a code row 0 := by
    refine GotWords.row_listed (c := case f) (e := ⟨a,code,row,0⟩) machine (by rw [show (case f).view.entries = _ from entries]; exact mem) fun x other _ => ?_
    rw [show (case f).view.entries = _ from entries] at other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl <;> decide
  have dynamic : (case f).dynamic 0 = true ∧ (case f).dynamic 1 = true := by
    unfold Case.dynamic
    rw [show (case f).plan.dynamic 0 = true from loaded_.1,show (case f).plan.dynamic 1 = true from loaded_.2.1,show (case f).place 0 = _ from places_.1,show (case f).place 1 = _ from places_.2.1]
    exact ⟨rfl,rfl⟩
  have finds_f : (case f).finds 0 1 = true := by
    unfold Case.finds Case.asks
    rw [bytes_,show (case f).view.symbol bytes 1 = _ from one,Option.any_some,show (case f).label 0 = "f" from rfl,name_f,show (case f).version 0 = none from rfl,dynamic.1]
    simp only [show letters "f" = [102] from by decide +kernel]
    rfl
  have finds_x : (case f).finds 1 2 = true := by
    unfold Case.finds Case.asks
    rw [bytes_,show (case f).view.symbol bytes 2 = _ from two,Option.any_some,show (case f).label 1 = "x" from rfl,name_x,show (case f).version 1 = none from rfl,dynamic.2]
    simp only [show letters "x" = [120] from by decide +kernel]
    rfl
  have part (k n : Nat) (some_ : k < 56) (fits : k+n ≤ 56) : (case f).near (0x168+k) n = some (360+k) := by
    unfold Case.near View.offset
    exact Relr.Mapping.mapRange_subrange (case f).file.read.layout (by rw [show (case f).file.bytes = bytes from own]; exact near') k n some_ fits
  have has (k : Nat) (l : List Nat) (some_ : k < 56) (fits : k+l.length ≤ 56) : (case f).has (0x168+k) l = ((List.range l.length).map (fun i => Relr.Elf.bytes bytes (360+k+i)) == l) := by
    unfold Case.has; rw [part k _ some_ fits,Option.any_some,bytes_]; cases l <;> rfl
  refine {
    placed := {aligned := by decide, stored := by decide, near := by unfold Case.near; rw [bytes_]; exact near, noted := rfl, threaded := nofun, allows := allows, closed := .inr (.inl (Case.writable_part free (by decide) (by decide)))}
    constant := ?_, bytes := by rw [bytes_]; decide +kernel, kind := kind, machine := machine, entries := entries, writes := writes_, calls := ⟨dynamic.1,?_⟩, offset := GotWords.thread_found (c := case f) machine (by_ (by simp)) finds_x }
  · unfold Case.constant
    rw [Case.writable_part free (by decide) (by decide),show (case f).view.allows 5 0x170 48 = true from allows,still _ _ (by decide)]; rfl
  · have start : (case f).skip 0x168 = 0x168 := by unfold Case.skip; rw [has 0 _ (by decide) (by decide),ite_eq_right (by decide +kernel)]
    have leads : (case f).leads (0x168+2) = some 0x1210 := by
      unfold Case.leads Case.displacement Case.number
      rw [part 2 4 (by decide) (by decide),Option.map_some,Option.map_some,bytes_]
      decide +kernel
    have plain : (case f).has 0x168 [0xf2] = false := (has 0 _ (by decide) (by decide)).trans (by decide +kernel)
    have jumps : (case f).has 0x168 [0xff,0x25] = true := (has 0 _ (by decide) (by decide)).trans (by decide +kernel)
    have jump : (case f).jump 0x168 = some 0x1210 := by
      unfold Case.jump
      simp only [plain,jumps,ite_true,ite_false,Bool.false_eq_true]
      exact leads
    have site := by_ (a := 0x1210) (code := 6) (row := 1) (by simp)
    have code_ : (case f).view.machine.request 6 = some .slot := by rw [show (case f).view.machine = .x86 from machine]; decide
    have entry : (case f).entry 0x168 false = some 0x1210 := by
      unfold Case.entry
      rw [start]
      have : (case f).constant 0x168 6 5 = true := by
        unfold Case.constant
        rw [Case.writable_part free (by decide) (by decide),show (case f).view.allows 5 0x168 6 = true from allows',still _ _ (by decide)]; rfl
      unfold GotWords.By at site
      simp [plain,jump,this,site,code_]
      rfl
    have direct : (case f).indirect 0 = false := by unfold Case.indirect; rw [show (case f).plan.kind 0 = 2 from kinds.1]; rfl
    unfold Case.calls
    rw [entry,Option.any_some,direct]
    have word := GotWords.word_by (c := case f) machine site
    have site' : (case f).view.sites[0x1210]? = some ⟨0x1210,6,1,0⟩ := site
    unfold Case.bound Case.slotted
    simp only [site',direct,word,Bool.false_and,Bool.false_eq_true,ite_false,Option.any_some,code_]
    rw [show Machine.x86.request 6 = some .slot by decide]
    simp [finds_f]

end BorrowedProgram
