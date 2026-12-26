import DriverScanDirectRows
import DriverScanDirectStep
import ScanServes
import ScanHeard

/-! A PC32 reference to an ordinary definition in another object. The use
has SHN_UNDEF in the referring object. Its global flag byte comes from
scan_prepare, and scan_pre supplies pic = pie || shared. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanDirect
open Scan.Forms Scan.Static Scan.Loop bald_reloc_scan_loop bald_reloc_records
open SystemLink (Atom Reloc Plan Key)
open SystemLink.Meaning (Selection)
open SystemLink.Stages (Slots)

variable {σ : Type} [Foreign σ] [Calls σ]
variable {cx : FileCx (σ := σ)} {r : bald_elf_abi.Rela} {p : Selection}
variable {a : Atom} {i : Std.Usize} {text : X86Section} {rows : Relocations}

/-- Check the single global lookup used by this relocation. Other globals
may have different flags. -/
structure Use (cx : FileCx (σ := σ)) (r : bald_elf_abi.Rela) : Prop where
  fixed : cx.common.pic = false
  symbol : ∃ y, cx.obj.symbols.val[(row r).symbol]? = some y ∧ y.st_shndx = 0#u16
  flags : ∃ g f, globalAt cx (row r).symbol = some g ∧
    cx.global_flags.val[g.val]? = some f ∧ f &&& 1#u8 = 0#u8 ∧ f &&& 16#u8 = 0#u8

omit [Calls σ] in
private theorem Use.clear (use : Use cx r) {g} (at_ : globalAt cx (row r).symbol = some g)
    {f} (flag : cx.global_flags.val[g.val]? = some f) :
    f &&& 1#u8 = 0#u8 ∧ f &&& 16#u8 = 0#u8 := by
  obtain ⟨g',f',hg,hf,bits⟩ := use.flags
  cases Option.some.inj (hg.symm.trans at_)
  cases Option.some.inj (hf.symm.trans flag)
  exact bits

theorem Use.home (use : Use cx r) : Home cx (row r).symbol := by
  intro si g idx got f flag
  rw [global_exact,idx] at got
  have bit := congrArg (·.val) (use.clear (by simpa using got) flag).1
  rw [UScalar.val_and] at bit
  exact (Nat.and_two_pow_sub_one_eq_mod f.val 1).symm.trans bit

omit [Calls σ] in
theorem Use.unnamed (use : Use cx r) : ifuncsOf cx r = [] := by
  obtain ⟨g,f,hg,hf,_,clear⟩ := use.flags
  simp [ifuncsOf,ifuncAt,hg,hf,clear]

theorem Use.agree (use : Use cx r) {k : Key} {file section_ off : Nat}
    (exe : p.options.kind = .exec) (target : p.plan.place k = .inside file section_ off)
    (ordinary : p.plan.kind k ≠ 10) : Scan.Loop.Agree p cx r k := by
  have fixed : p.plan.shared = false := by
    change (p.options.kind == .shared) = false
    rw [exe]; rfl
  have local_ : Slots.bound p k = false := by simp [Slots.bound,Plan.dynamic,target,fixed]
  have impossible : ∀ g, Names cx r g → Shared cx g → False := by
    rintro g named ⟨f,hf,set,_,_⟩
    obtain ⟨t,_,idx⟩ := Scan.Static.symbol r
    let si := Std.Usize.ofNat t.val (by scalar_tac)
    have eq : si.val = (row r).symbol := by simpa [si] using idx
    have got := named si eq
    rw [global_exact,eq] at got
    exact set (use.clear (by simpa using got) hf).1
  refine ⟨by rw [exe,use.fixed]; rfl,fun _ => local_,fun g n h => (impossible g n h).elim,?_,?_⟩
  · rintro g n ⟨f,h,b,c,d,_⟩
    exact (impossible g n ⟨f,h,b,c,d⟩).elim
  · simp [Slots.indirect,ordinary]

theorem Use.asked (use : Use cx r) (pc : (row r).code = 2) :
    Asked false cx text rows i r [] [] 0#usize := by
  refine .own use.home ?_ (.inl (by rw [pc]; decide))
  intro n idx y found
  obtain ⟨z,at_,undef⟩ := use.symbol
  rw [idx,at_] at found
  cases found
  exact .inr (.inl undef)

theorem shownBytes {b : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    {s : Relr.Elf.Objects.Section} {l : List Nat}
    (shown : Scan.Static.Shows ⟨b,f,s⟩ l) (i : Nat) :
    Relr.Elf.bytes (b.extract s.start (s.start+s.size)) i = l[i]?.getD 0 := by
  have size : s.size = l.length := shown.size
  have get (x : ByteArray) (j : Nat) :
      Relr.Elf.bytes x j = (x.data[j]?.map (·.toNat)).getD 0 := by
    unfold Relr.Elf.bytes
    by_cases h : j < x.size <;> simp [h,ByteArray.get]
  rw [get,ByteArray.data_extract,Array.getElem?_extract]
  by_cases lt : i < l.length
  · have read := shown.read i 1 lt
    simp only [TlsLower.View.read,size,show i + 1 ≤ l.length from lt,ite_true,
      Relr.Store.read,List.range_one,List.map_cons,List.map_nil,Nat.add_zero] at read
    have byte := congrArg (fun xs => xs[0]?) read
    simp [get] at byte
    by_cases room : s.start+i < b.data.size
    · rw [ite_eq_left (by omega),← byte]; rfl
    · rw [ite_eq_right (by omega),← byte,Array.getElem?_eq_none (by omega)]; rfl
  · rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega)]; rfl

/-- The conclusions refer to the original source row, including its symbol
(which Same alone does not compare). -/
structure Served (p : Selection) (a : Atom) (n : Nat) (cx : FileCx (σ := σ))
    (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela) : Prop where
  read : Relocations.get rows i = ok (some r)
  pc : (row r).code = 2
  present : (Slots.source p a).relocs[n]? = some (Reloc.ofCrel (row r))
  same : Scan.Loop.Same p a n text r
  agree : Scan.Loop.Agree p cx r (p.link.key a.file (Slots.source p a).relocs[n]!.symbol)
  inside : (row r).offset + 4 ≤ text.bytes.val.length
  asked : Asked false cx text rows i r [] [] 0#usize
  serves : ∀ slots changes, Slots.serves p slots changes a n = true

theorem served {q : Plan} {n file section_ off : Nat}
    (machine : p.options.machine = .x86) (exe : p.options.kind = .exec)
    (scan : Plan.scan p.options p.link p.atoms = .ok q) (kept : a ∈ p.atoms)
    (got : Relocations.get rows i = ok (some r))
    (original : Slots.source p a = a.data)
    (present : a.data.relocs[n]? = some (Reloc.ofCrel (row r)))
    (data : ∀ j, Relr.Elf.bytes a.data.data j = (nats text.bytes)[j]?.getD 0)
    (size : a.data.size = (nats text.bytes).length)
    (pc : (row r).code = 2) (use : Use cx r)
    (target : p.plan.place (p.link.key a.file (row r).symbol) = .inside file section_ off)
    (ordinary : p.plan.kind (p.link.key a.file (row r).symbol) ≠ 10) :
    Served p a n cx text rows i r := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp present
  have is : (Slots.source p a).relocs[n]! = Reloc.ofCrel (row r) := by
    rw [original,getElem!_pos a.data.relocs n lt,eq]
  have same : Scan.Loop.Same p a n text r := by
    constructor
    · rw [is]; rfl
    · rw [is]; rfl
    · intro neg
      rw [is,Reloc.ofCrel,neg]; rfl
    · rw [original]; exact data
    · rw [original]; exact size
  have inside := width machine scan kept (Array.mem_of_getElem? present) pc
  change (row r).offset + 4 ≤ a.data.size at inside
  rw [size,Scan.Forms.size] at inside
  have agree : Scan.Loop.Agree p cx r (p.link.key a.file (Slots.source p a).relocs[n]!.symbol) := by
    rw [is]; exact use.agree exe target ordinary
  have asked := use.asked (text := text) (rows := rows) (i := i) pc
  refine ⟨got,pc,by rw [original]; exact present,same,agree,inside,asked,?_⟩
  intro slots changes
  refine program_served same (by unfold Slots.program; rw [exe]; rfl) agree
    (by rw [exe]; rfl) ?_ ?_ (by simp) (by omega) inside asked
  · constructor
    · simp
    · simp
    · simp [pc]
    · simp
    · simp [use.unnamed]
  · intro slot h
    rw [pc] at h
    contradiction

/-- Specialize the scan's Held contract at the same file and section
as the selected reader. The atom is retained without instruction edits.
The index in the conclusion counts active rows, even in earlier tables. -/
theorem fromScan {q : Plan} {file raw : SystemLink.ObjectFile} {f : Relr.Elf.Objects.FileInfo}
    {x : X86 (σ := σ)} {rs : Nat → Relocations} {texts : Nat → X86Section}
    {j : Std.Usize} {s : Relr.Elf.Objects.Section} {dest sec off : Nat}
    (machine : p.options.machine = .x86) (exe : p.options.kind = .exec)
    (scan : Plan.scan p.options p.link p.atoms = .ok q) (kept : a ∈ p.atoms)
    (slot : p.link.source.files[a.file]? = some file)
    (sel : Selected file raw f) (plain : DriverPCNumber.plain file = true)
    (sectionAt : file.sections[a.data.index]? = some a.data) (live : a.data.alloc = true)
    (idx : j.val = a.data.index) (head : f.sections[j.val]? = some s)
    (loaded : s.flags &&& 2 ≠ 0) (stored : s.kind ≠ 8 ∧ s.kind ≠ 0 ∧ s.flags &&& 0x800 = 0)
    (rela : ∀ t ∈ LinkObjects.tablesFor f s, t.kind = 4 ∧ t.stride = 24)
    (held : Held x cx rs texts file.bytes f)
    (got : Relocations.get (rs j.val) i = ok (some r))
    (pc : (row r).code = 2) (use : Use cx r)
    (target : p.plan.place (p.link.key a.file (row r).symbol) = .inside dest sec off)
    (ordinary : p.plan.kind (p.link.key a.file (row r).symbol) ≠ 10) :
    bald_input_types.ObjectFile.relas_for cx.obj j = ok (.Ok (rs j.val)) ∧
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx j (rs j.val) = ok (.Ok (texts j.val)) ∧
    ∃ records_, Edited.rowsFor file.bytes f s = some records_ ∧
      Served p a (ordinal records_ i.val) cx (texts j.val) (rs j.val) i r := by
  obtain ⟨_,_,t,at_,index,input⟩ := DriverPCNumber.sectionAt sel sectionAt
  rw [← idx] at at_
  cases Option.some.inj (at_.symm.trans head)
  obtain ⟨_,t',_,at',_,_,_,_,_,more⟩ := held.sections j (Array.getElem?_eq_some_iff.mp head).1
  cases Option.some.inj (at'.symm.trans head)
  obtain ⟨tables,section_,shown,matchRows⟩ := more loaded
  obtain ⟨l,read,active⟩ := records sel plain sectionAt live index rela
  have pos : count (rs j.val) ≠ 0 := by
    intro zero
    rw [past _ _ (by omega)] at got
    simp at got
  have view := shown stored.1 stored.2.1 pos
  have atRow := (matchRows stored.2.2 l read).2 i r got
  have found := activeAt atRow pc
  rw [← active,Array.getElem?_toList] at found
  have original : Slots.source p a = a.data := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp slot
    obtain ⟨lt',eq'⟩ := Array.getElem?_eq_some_iff.mp sectionAt
    unfold Slots.source
    rw [getElem!_pos p.link.source.files a.file lt,eq,getElem!_pos file.sections a.data.index lt',eq']
    simp
  refine ⟨tables,section_,l,read,served machine exe scan kept got original found ?_
    (input.size.trans view.size) pc use target ordinary⟩
  rw [input.data live stored.1]
  exact shownBytes view

/-- Run the very row that the claim sees. With the static class table
there is no absolute word, import, or other change to demands. -/
theorem Served.run {n : Nat} (h : Served p a n cx text rows i r)
    (x : X86 (σ := σ)) (absolute : Bool)
    (table : _root_.bald_reloc_scan_x86_64_classes.build_rclass false false false false absolute = ok x.classes)
    (direct : cx.common.gnu_hidden_calls = false)
    (j : Std.Usize) (out : demands.Demands) :
    scan_relocation false (target (σ := σ)) x text cx (j,rows,i) true out =
      ok (.Ok 1#usize,x,text,out) :=
  step x absolute table cx direct j text out h.read h.pc

#print axioms Served.run
#print axioms fromScan
#print axioms Use.agree
#print axioms Use.asked
#print axioms served
end LinkReference.Equivalence.DriverScanDirect
