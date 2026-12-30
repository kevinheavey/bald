import GotWords

/-! A library with each kind of word for a thread-local variable, and with a stub for an indirect function. It asks for the variable `x` of another file, has a variable `y` of its own, and
its code calls the local IFUNC `g` through the stub. It has 744 bytes: one segment for code and one for data, the thread-local block behind both, and the words of the GOT from 0x1298 on. -/
open SystemLink SystemLink.Meaning GotWords
namespace ThreadFile
open private parse from SystemLinkAudit

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,4,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,2,0,0,0,0,0,0,24,2,0,0,0,0,0,0,0,16,0,0,0,0,0,0,1,0,0,0,6,0,0,0,24,2,0,0,0,0,0,0,24,18,0,0,0,0,0,0,24,18,0,0,0,0,0,0,208,0,0,0,0,0,0,0,208,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,24,2,0,0,0,0,0,0,24,18,0,0,0,0,0,0,24,18,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,232,2,0,0,0,0,0,0,232,18,0,0,0,0,0,0,232,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,120,0,0,0,0,0,0,152,18,0,0,0,0,0,0,16,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,160,18,0,0,0,0,0,0,17,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,168,18,0,0,0,0,0,0,18,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,176,18,0,0,0,0,0,0,36,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,192,18,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,208,18,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,216,18,0,0,0,0,0,0,37,0,0,0,0,0,0,0,22,2,0,0,0,0,0,0,255,37,210,16,0,0,144,144,144,144,144,144,144,144,144,144,232,235,255,255,255,195,195,144,5,0,0,0,0,0,0,0,80,1,0,0,0,0,0,0,6,0,0,0,0,0,0,0,32,1,0,0,0,0,0,0,10,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,88,1,0,0,0,0,0,0,8,0,0,0,0,0,0,0,168,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

def rows : List Entry := [⟨0x1298,16,1,0⟩,⟨0x12a0,17,1,0⟩,⟨0x12a8,18,1,0⟩,⟨0x12b0,36,1,0⟩,⟨0x12c0,16,0,0⟩,⟨0x12d0,18,0,0⟩,⟨0x12d8,37,0,534⟩]
def spans : List (Nat × Nat) := [(0x1298,8),(0x12a0,8),(0x12a8,8),(0x12b0,16),(0x12c0,8),(0x12d0,8),(0x12d8,8)]

/-- What the proofs read from the file. -/
def facts (v : View) : Bool :=
  v.machine == .x86 && v.kind == 3 && v.entries == rows && v.writes bytes == spans && v.template == some (0x12e8,0,8,8) && v.symbol bytes 1 == some ⟨[120],false,0,none,none⟩ &&
    v.offset bytes 0x12c8 8 == some 712 && v.offset bytes 512 16 == some 512 && v.allows 5 512 16 &&
    !(v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < 512+16 && 512 < s.vaddr+s.memsz)

theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 none = .ok w ∧ w.writes bytes = spans ∧
      (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧ facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    have : (match parse bytes .x86 none with
      | .error _ => false
      | .ok w => w.writes bytes == spans && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) &&
          facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
    split at this
    · cases this
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at this
      exact ⟨w,ok,this.1.1,by simp [this.1.2],this.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = spans.toArray := by
      unfold View.spans
      rw [writes]
      simp [List.mergeSort,spans]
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
    unfold File.open at h
    split at h
    · rename_i v ok'
      cases h
      rw [read] at ok'
      cases ok'
      exact ⟨_,rfl,rfl,all⟩
    · cases h

/-! ## The link -/

def code : Contribution := ⟨1,".text",1,6,16,8,0,0,⟨#[0xe8,0,0,0,0,0xc3,0xc3,0x90]⟩,#[⟨1,4,2,-4,none,none⟩]⟩
def block : Contribution := ⟨2,".tbss",8,0x403,8,8,0,0,.empty,#[]⟩
def object : ObjectFile := { (default : ObjectFile) with
  path := "a.o"
  machine := .x86
  sections := #[default,code,block]
  symbols := #[default,⟨"y",0,6,0,.inside 2,0,8,0⟩,⟨"g",0,10,0,.inside 1,6,1,0⟩,⟨"x",1,6,0,.undefined,0,0,0⟩] }
def program : Selection where
  options := {kind := .shared}
  atoms := #[⟨0,code⟩,⟨0,block⟩]
  link := ⟨{files := #[object], names := #[#[none,none,none,some 0]], globals := #[{name := "x", strong := true, regular := true}], dropped := #[{}]},#[1]⟩
/-- The code is at 528 and the variable at 0x12e8. -/
def places : Places := {count := 2, base := (({} : Std.HashMap Section Nat).insert (0,1) 528).insert (0,2) 0x12e8}

def case (f : File) : Case := ⟨program,places,f⟩

/-- What the examples need. -/
structure Reads (c : Case) : Prop where
  machine : c.view.machine = .x86
  entries : c.view.entries = rows
  writes : c.view.writes c.bytes = spans
  block : c.block = (0x12e8,0x12f0)
  template : c.view.template.isSome = true
  symbol : c.view.symbol c.bytes 1 = some ⟨[120],false,0,none,none⟩
  near : c.near 0x12c8 8 = some 712
  stub : c.near 512 16 = some 512
  allows : c.view.allows 5 512 16 = true
  closed : c.writable 512 16 = false

theorem reads {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : Reads (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨machine,kind⟩,list⟩,writes⟩,template⟩,symbol⟩,near⟩,stub⟩,allows⟩,closed⟩ := all
  rw [← own] at symbol near stub
  refine ⟨machine,list,?_,?_,?_,symbol,near,stub,allows,?_⟩
  · change f.view.writes f.bytes = _
    rw [own]; exact writes
  · unfold Case.block
    rw [show (case f).view.template = _ from template]
    rfl
  · rw [show (case f).view.template = _ from template]; rfl
  · rw [Case.writable_plain _ rfl]; exact closed

variable {f : File}

theorem listed (r : Reads (case f)) {e : Entry} (mem : e ∈ rows) : By (case f) e.site e.code e.row e.addend := by
  refine GotWords.row_listed r.machine (by rw [r.entries]; exact mem) fun x mem' _ => ?_
  rw [r.entries] at mem'
  have all : ∀ x ∈ rows, x.code ≠ 5 := by decide
  exact all x mem'

/-- The loader finds `x` by the only symbol. -/
theorem finds (r : Reads (case f)) : (case f).finds 0 1 = true := by
  have plain : splitVersion "x" = ("x",none) := by
    have : "x".splitOn "@" = ["x"] := by
      unfold String.splitOn
      rw [ite_eq_right (by decide),String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide),String.splitOnAux,ite_eq_left (by decide)]
      decide +kernel
    simp [splitVersion,this]
  unfold Case.finds Case.asks Case.dynamic
  rw [r.symbol,Option.any_some,show (case f).label 0 = "x" from rfl,plain,show (case f).version 0 = none from rfl,show (case f).plan.dynamic 0 = true from (by decide +kernel : program.plan.dynamic 0 = true),
    show (case f).loaded = true from rfl,Bool.or_true]
  simp only [show letters "x" = [120] from by decide +kernel]
  rfl

theorem base (n : Nat) (a : Nat) (is : n = 1 ∧ a = 528 ∨ n = 2 ∧ a = 0x12e8) : (case f).places.base[((0,n) : Section)]? = some a := by
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [case,places,Std.HashMap.getElem_insert]

/-- The variable `y` is the first of the block. -/
theorem owns (r : Reads (case f)) : (case f).owns 2 0x12e8 0 = true := by
  have at_ : (case f).place 2 = .inside 0 2 0 := (by decide +kernel : program.link.place 2 = .inside 0 2 0)
  unfold Case.owns Case.stands
  rw [at_]
  simp only [r.template,Bool.true_and]
  have still : (case f).dynamic 2 = false := by
    unfold Case.dynamic
    rw [show (case f).plan.dynamic 2 = false from (by decide +kernel : program.plan.dynamic 2 = false)]; rfl
  have direct : (case f).indirect 2 = false := by
    unfold Case.indirect
    rw [show (case f).plan.kind 2 = 6 from (by decide +kernel : program.plan.kind 2 = 6)]; rfl
  rw [still,direct]
  unfold Case.home
  rw [show (case f).link.source.files[0]!.sections[2]! = block from rfl,base 2 0x12e8 (.inr ⟨rfl,rfl⟩)]
  rfl

theorem zero (own : f.bytes = bytes) (r : Reads (case f)) : Stays (case f) 0x12c8 0 where
  free := unlisted (by rw [r.entries]; decide)
  number := by
    unfold Case.number
    rw [r.near,show (case f).bytes = bytes from own]
    decide +kernel
  still := by
    unfold File.still
    rw [show (case f).file.view.writes (case f).file.bytes = _ from r.writes]
    decide

theorem has_ (own : f.bytes = bytes) (r : Reads (case f)) (k : Nat) (code : List Nat) (some_ : 0 < code.length) (fits : k + code.length ≤ 16) :
    (case f).has (512+k) code = ((List.range code.length).map (fun i => Relr.Elf.bytes bytes (512+k+i)) == code) := by
  unfold Case.has
  rw [FileRows.near_part r.stub some_ fits,Option.any_some,show (case f).bytes = bytes from own]; cases code <;> rfl

/-- The stub at 512 jumps through the word at 0x12d8. -/
theorem jumps (own : f.bytes = bytes) (r : Reads (case f)) : (case f).entry 512 false = some 0x12d8 := by
  have skip : (case f).skip 512 = 512 := by
    unfold Case.skip
    rw [show (512 : Nat) = 512+0 from rfl,has_ own r 0 Case.endbr (by decide) (by decide),show ((List.range Case.endbr.length).map (fun i => Relr.Elf.bytes bytes (512+0+i)) == Case.endbr) = false by decide +kernel]
    rfl
  have prefixed : (case f).has 512 [0xf2] = false := by
    rw [show (512 : Nat) = 512+0 from rfl,has_ own r 0 _ (by decide) (by decide)]; decide +kernel
  have indirect_ : (case f).has 512 [0xff,0x25] = true := by
    rw [show (512 : Nat) = 512+0 from rfl,has_ own r 0 _ (by decide) (by decide)]; decide +kernel
  have leads : (case f).leads 514 = some 0x12d8 := by
    unfold Case.leads Case.displacement Case.number
    rw [show 514 = 512+2 from rfl,FileRows.near_part r.stub (k := 2) (m := 4) (by decide) (by decide),show (case f).bytes = bytes from own]
    decide +kernel
  have quiet : (case f).constant 512 6 5 = true := by
    have whole : (case f).constant 512 16 5 = true := by
      unfold Case.constant File.still
      rw [r.allows,r.closed,show (case f).file.view.writes (case f).file.bytes = _ from r.writes]
      decide
    simpa using FileRows.constant_part whole (k := 0) (m := 6) (by decide) (by decide)
  have jump : (case f).jump 512 = some 0x12d8 := by
    unfold Case.jump
    simp only [prefixed,Bool.false_eq_true,ite_false,indirect_,ite_true]
    exact leads
  have late : ((case f).view.sites[(0x12d8 : Nat)]?).any (fun e => (case f).view.machine.request e.code == some .jump) = false := by
    rw [show (case f).view.sites[(0x12d8 : Nat)]? = _ from listed r (e := ⟨0x12d8,37,0,534⟩) (by decide),r.machine]
    decide
  unfold Case.entry
  simp only [skip,prefixed,Nat.sub_self,Nat.zero_add,Bool.false_eq_true,ite_false,quiet,Bool.not_false,Bool.true_or,Bool.and_self,jump]
  simp [late,guard]

/-- No variable of the program is in the way of that word. -/
theorem foreign : (case f).foreign 0x12d8 = true := by
  have present : (case f).present = [(0,528),(1,0x12e8)] := by
    unfold Case.present
    rw [show (case f).program.atoms.size = 2 from rfl,show List.range 2 = [0,1] from rfl]
    have one := base (f := f) 1 528 (.inl ⟨rfl,rfl⟩)
    have two := base (f := f) 2 0x12e8 (.inr ⟨rfl,rfl⟩)
    rw [List.filterMap_cons_some (b := (0,528)) (by change Option.map _ ((case f).places.base[((0,1) : Section)]?) = _; rw [one]; rfl),
      List.filterMap_cons_some (b := (1,0x12e8)) (by change Option.map _ ((case f).places.base[((0,2) : Section)]?) = _; rw [two]; rfl)]
    rfl
  have data : (case f).data 0 = code := by
    change (if _ then _ else if _ then code else code) = _
    split
    · rfl
    · split <;> rfl
  unfold Case.foreign
  rw [present]
  simp [data,show code.writes = false from rfl]

theorem indirect : (case f).indirect 3 = true ∧ (case f).place 3 = .inside 0 1 6 ∧ (case f).home (0,1) 6 = some 534 := by
  have still : (case f).plan.dynamic 3 = false := (by decide +kernel : program.plan.dynamic 3 = false)
  refine ⟨?_,(by decide +kernel : program.link.place 3 = .inside 0 1 6),?_⟩
  · unfold Case.indirect Case.dynamic
    rw [show (case f).plan.kind 3 = 10 from (by decide +kernel : program.plan.kind 3 = 10),still]
    rfl
  · unfold Case.home
    rw [base 1 528 (.inl ⟨rfl,rfl⟩)]; rfl

/-- **A call to the stub runs `g`.** -/
theorem stub_runs (own : f.bytes = bytes) (r : Reads (case f)) : (case f).calls 512 3 false = true := by
  obtain ⟨a,b,c⟩ := indirect (f := f)
  exact FileRows.calls_resolver r.machine (jumps own r) (listed r (e := ⟨0x12d8,37,0,534⟩) (by decide)) rfl a b c foreign

#print axioms opens
#print axioms finds
#print axioms owns
#print axioms stub_runs
end ThreadFile
