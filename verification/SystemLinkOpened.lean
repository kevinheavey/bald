import SystemLinkMeaning
import Lean

/-! When the claim's reader accepts a file (`opened`): it has the headers of an x86-64 file, its segments don't overlap, each table that the
dynamic section names is there as a whole, and no two writes of the loader share a byte. Other modules prove these parts for Bald's files. -/
namespace SystemLink.View
open Relr Relr.Elf

open Lean Elab Term in
/-- A function that its module keeps to itself. -/
elab "hidden% " m:ident n:ident : term => return mkConst (mkPrivateNameCore m.getId n.getId)

open Lean Elab Tactic Meta in
/-- Unfold it in the goal. -/
elab "reveal " m:ident n:ident : tactic => do
  let name := mkPrivateNameCore m.getId n.getId
  liftMetaTactic fun g => return [← g.replaceTargetDefEq (← Core.betaReduce (← deltaExpand (← instantiateMVars (← g.getType)) (· == name)))]

/-! # The parts of a file -/

/-- The program headers. -/
def programs (b : ByteArray) : List Format.Program :=
  (List.range (Elf.number b 56 2)).map fun i => Machine.x86.format.readProgram b (Elf.number b 32 8+56*i)

def mapped (h : Format.Program) : Mapping.Segment := ⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩
def segments_ (b : ByteArray) : List Mapping.Segment := (programs b).map mapped

/-- One table of relocations. GNU ld can leave rows without a type. -/
def rows (b : ByteArray) : Option Table → List Entry
  | none => []
  | some t => (List.range (t.size/24)).filterMap fun i =>
    let p := t.offset+24*i
    let (row,code) := Machine.x86.format.info (Machine.x86.format.address b (p+8))
    if code == 0 then none else some ⟨Machine.x86.format.address b p,code,row,Machine.x86.format.address b (p+16)⟩

theorem rela_is (b : ByteArray) (ss : List Mapping.Segment) (t : Option Table) : (hidden% SystemLinkAudit SystemLink.View.rela) .x86 b ss t = rows b t := by
  reveal SystemLinkAudit SystemLink.View.rela
  cases t with
  | none => rfl
  | some t =>
    have size : Machine.x86.relocation = 24 := rfl
    have word : Machine.x86.word = 8 := rfl
    have place : Machine.x86.inPlace = false := rfl
    simp only [size,word,place,rows,Bool.false_eq_true,ite_false]

/-- The table of relocations for functions, if the file has one of its own. -/
def jumps (b : ByteArray) (ss : List Mapping.Segment) (ts : Tags) (direct : Option Table) : Result (Option Table) :=
  match ts.lookup 23, ts.lookup 2, ts.lookup 20 with
  | none, none, none => .ok direct
  | some _, some 0, some _ => .ok direct
  | some p, some n, some 7 => match Mapping.mapRange ss b.size p n with
    | some off => .ok (some ⟨p,off,n⟩)
    | none => .error "unmapped PLT relocations"
  | _, _, _ => .error "incomplete PLT tags"

/-- The packed relocations, whose addends are in the words that they change. -/
def packedRows (b : ByteArray) (ss : List Mapping.Segment) (sites : List Nat) : List Entry :=
  (sites.map fun p => (⟨p,8,0,Elf.number b ((Mapping.mapRange ss b.size p 8).getD 0) 8⟩ : Entry)).reverse

theorem gathered {α β : Type} {f : α → List β → Result (ForInStep (List β))} {g : α → β} : ∀ (xs : List α) (out : List β),
    (∀ x ∈ xs, ∀ s, f x s = .ok (.yield (g x :: s))) → forIn xs out f = .ok ((xs.map g).reverse ++ out)
  | [], _, _ => rfl
  | x :: xs, out, each => by
    rw [List.forIn_cons,each x List.mem_cons_self]
    simp only [bind,Except.bind]
    rw [gathered xs (g x :: out) fun y my => each y (List.mem_cons_of_mem _ my)]
    simp

/-- The parts of a file that the reader looks at, each as it should be. `startup` bounds the relocations that a program without a dynamic section applies itself. -/
structure Parts (b : ByteArray) (startup : Option (Nat × Nat)) where
  tags : Tags
  direct : Option Table
  packed : Option Table
  main : Option Table
  plt : Option Table
  sites : List Nat
  versions : List (Nat × List Nat × List Nat)
  optional : List Nat
  own : List (Nat × List Nat)
  /-- The start of an ELF file for x86-64, whose program headers have the usual size. -/
  first : b.size ≥ 64 ∧ (∀ i < 7, bytes b i = [0x7f,0x45,0x4c,0x46,2,1,1][i]!) ∧ Elf.number b 18 2 = 62 ∧ Elf.number b 54 2 = 56
  heads : Elf.number b 32 8+56*Elf.number b 56 2 ≤ b.size
  layout : Mapping.layoutOk (segments_ b) b.size = true
  dynamic : (∃ d, (segments_ b).filter (·.kind == 2) = [d] ∧ startup = none ∧ Mapping.mapRange (segments_ b) b.size d.vaddr d.filesz = some d.offset ∧
      directory .x86 b d = .ok tags ∧ direct = none) ∨
    ∃ x y, (segments_ b).filter (·.kind == 2) = [] ∧ startup = some (x,y) ∧ x ≤ y ∧ (y-x) % 24 = 0 ∧ tags = [] ∧
      if x = y then direct = none else ∃ off, Mapping.mapRange (segments_ b) b.size x (y-x) = some off ∧ direct = some ⟨x,off,y-x⟩
  relr : table b (segments_ b) tags 36 35 37 8 = .ok packed
  words : readIncremental (payload b packed) = some sites
  there : ∀ p ∈ sites, (Mapping.mapRange (segments_ b) b.size p 8).isSome
  rela : table b (segments_ b) tags 7 8 9 24 = .ok main
  plt_ : jumps b (segments_ b) tags direct = .ok plt
  names_ : names Elf.number b (segments_ b) tags = .ok (versions,optional,own)
  sections : Elf.number b 40 8 = 0 ∨ Elf.number b 40 8+64*Machine.x86.format.sectionCount b ≤ b.size

variable {b : ByteArray} {startup : Option (Nat × Nat)}

/-- What the reader makes of them, without the index of the relocations. -/
def Parts.view (p : Parts b startup) : View where
  machine := .x86
  kind := Elf.number b 16 2
  start := Elf.number b 24 8
  segments := segments_ b
  access := (programs b).map fun h => (mapped h,h.flags,h.align)
  physical := (programs b).map fun h => (mapped h,h.load)
  tags := p.tags
  interp := ((segments_ b).find? (·.kind == 3)).map fun s => (List.range (min s.filesz b.size)).map fun i => bytes b (s.offset+i)
  entries := packedRows b (segments_ b) p.sites ++ rows b p.main ++ rows b p.plt
  sites := {}
  versions := p.versions
  optional := p.optional
  own := p.own

theorem Parts.parsed (p : Parts b startup) : (hidden% SystemLinkAudit SystemLink.View.parse) b .x86 startup = .ok p.view := by
  obtain ⟨ts,direct,packed,main,plt,sites,versions,optional,own,first,heads,layout,dynamic,relr,words,there,rela,plt_,names_,sections⟩ := p
  unfold Parts.view
  obtain ⟨long,ident,machine,wide⟩ := first
  reveal SystemLinkAudit SystemLink.View.parse
  have header : Machine.x86.format.header = 64 := rfl
  have entry : Machine.x86.format.program = 56 := rfl
  have code : Machine.x86.code = 62 := rfl
  have read : Machine.x86.read = Elf.number := rfl
  have start : Machine.x86.format.programs b = (Elf.number b 32 8,Elf.number b 56 2) := rfl
  have word : Machine.x86.word = 8 := rfl
  have size : Machine.x86.relocation = 24 := rfl
  have place : Machine.x86.inPlace = false := rfl
  have table_ : Machine.x86.format.sections b = Elf.number b 40 8 := rfl
  have row : Machine.x86.format.section_ = 64 := rfl
  have plain : (Machine.x86.format == {}) = true := rfl
  have named : (List.range 7).all (fun i => bytes b i == ((Machine.x86.format.ident[i]?).getD 0).toNat) = true := by
    rw [List.all_eq_true]
    intro i mi
    have lt := List.mem_range.mp mi
    rw [beq_iff_eq,ident i lt]
    revert i; decide
  have ok_ (c : Bool) (s : String) (h : c = true) : require c s = (.ok () : Result Unit) := by subst h; rfl
  have all : (List.range (Elf.number b 56 2)).map (fun i => Machine.x86.format.readProgram b (Elf.number b 32 8+56*i)) = programs b := rfl
  have first_ : ((programs b).map fun h => ((⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩ : Mapping.Segment),h.flags,h.align)).map (fun x => x.1) = segments_ b := by
    rw [List.map_map]; rfl
  dsimp only
  rw [ok_ _ _ (by simp [header,entry,code,read,named,machine,wide,long])]
  simp only [start,entry,all,first_,word,size,place,table_,row,plain,read,Bool.false_eq_true,ite_false,ite_true]
  rw [ok_ _ _ (by simpa using heads),ok_ _ _ layout]
  have more : require (Elf.number b 40 8 == 0 || decide (Elf.number b 40 8+64*Machine.x86.format.sectionCount b ≤ b.size)) "truncated section headers" = .ok () :=
    ok_ _ _ (by simpa using sections)
  have loop (f : Nat → List Entry → Result (ForInStep (List Entry))) (each : ∀ p ∈ sites, ∀ s, f p s = match Mapping.mapRange (segments_ b) b.size p 8 with
      | some off => .ok (.yield (⟨p,8,0,Elf.number b off 8⟩ :: s))
      | none => .error "unmapped packed relocation") : forIn sites [] f = .ok (packedRows b (segments_ b) sites) := by
    rw [gathered (g := fun p => ⟨p,8,0,Elf.number b ((Mapping.mapRange (segments_ b) b.size p 8).getD 0) 8⟩) sites [] fun p mp s => ?_]
    · rw [List.append_nil]; rfl
    · rw [each p mp s]
      obtain ⟨off,is⟩ := Option.isSome_iff_exists.mp (there p mp)
      rw [is]; rfl
  simp only [rela_is]
  unfold jumps at plt_
  rcases dynamic with ⟨d,one,rfl,place_,led,rfl⟩ | ⟨x,y,none_,rfl,le,whole,rfl,maps⟩
  · simp only [one]
    rw [ok_ _ _ (by simpa using place_)]
    simp only [led,relr,words,rela,names_,more,bind,Except.bind,pure,Except.pure]
    rw [loop _ fun p _ s => by cases Mapping.mapRange (segments_ b) b.size p 8 <;> rfl]
    split at plt_
    · next a c e => cases plt_; simp only [a,c,e]; rfl
    · next a c e => cases plt_; simp only [a,c,e]; rfl
    · next a c e =>
      split at plt_
      · next off is => cases plt_; simp only [a,c,e,is]; rfl
      · cases plt_
    · cases plt_
  · simp only [none_]
    rw [ok_ _ _ (by simp [le,whole])]
    change Except.ok direct = _ at plt_
    cases plt_
    by_cases same : x = y
    · subst same
      simp only [ite_true] at maps
      subst maps
      simp only [relr,words,rela,names_,more,bind,Except.bind,pure,Except.pure,beq_self_eq_true,ite_true]
      rw [loop _ fun p _ s => by cases Mapping.mapRange (segments_ b) b.size p 8 <;> rfl]
      rfl
    · simp only [same,ite_false] at maps
      obtain ⟨off,is,rfl⟩ := maps
      have other : (x == y) = false := by simpa using same
      simp only [other,is,relr,words,rela,names_,more,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,ite_false]
      rw [loop _ fun p _ s => by cases Mapping.mapRange (segments_ b) b.size p 8 <;> rfl]
      rfl

/-- Writes that share no byte are in order once they are sorted. -/
theorem sorted_apart {l : List (Nat × Nat)} (apart : l.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) (some_ : ∀ w ∈ l, 0 < w.2) :
    Compare.ordered (l.mergeSort fun s t => s.1 ≤ t.1).toArray = true := by
  have perm := List.mergeSort_perm l fun s t => s.1 ≤ t.1
  have order : (l.mergeSort fun s t => s.1 ≤ t.1).Pairwise fun s t => s.1 ≤ t.1 := by
    have := List.pairwise_mergeSort (le := fun s t : Nat × Nat => decide (s.1 ≤ t.1)) (fun a b c => by simpa using Nat.le_trans) (fun a b => by simpa using Nat.le_total _ _) l
    simpa using this
  have still := (List.Perm.pairwise_iff (fun h => h.symm) perm).mpr apart
  have size : ∀ w ∈ l.mergeSort fun s t => s.1 ≤ t.1, 0 < w.2 := fun w mw => some_ w (perm.mem_iff.mp mw)
  generalize (l.mergeSort fun s t => s.1 ≤ t.1) = m at order still size
  unfold Compare.ordered
  rw [List.all_eq_true]
  intro i mi
  have lt := List.mem_range.mp mi
  rw [List.size_toArray] at lt
  have a := List.pairwise_iff_getElem.mp order i (i+1) (by omega) (by omega) (by omega)
  have c := List.pairwise_iff_getElem.mp still i (i+1) (by omega) (by omega) (by omega)
  have d := size m[i+1] (List.getElem_mem _)
  rw [decide_eq_true_eq,getElem!_pos _ i (by simp; omega),getElem!_pos _ (i+1) (by simp; omega)]
  simp only [List.getElem_toArray]
  omega

/-- **The reader accepts the file**, if the loader changes no byte twice. -/
theorem Parts.opened (p : Parts b startup) (apart : (p.view.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1)
    (some_ : ∀ w ∈ p.view.writes b, 0 < w.2) : ∃ f, Meaning.File.open b startup = .ok f ∧
      f.view = {p.view with sites := p.view.entries.foldl (fun m e => m.insert e.site e) {}} := by
  have run : View.read b .x86 startup = .ok {p.view with sites := p.view.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    rw [p.parsed]
    simp only [bind,Except.bind]
    have good : (Mapping.layoutOk p.view.segments b.size && p.view.machine == .x86 && Compare.ordered (p.view.spans b)) = true := by
      rw [Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨p.layout,rfl⟩,sorted_apart apart some_⟩
    rw [ite_eq_left good]; rfl
  unfold Meaning.File.open
  split
  · next v is => rw [run] at is; cases is; exact ⟨_,rfl,rfl⟩
  · next e is => rw [run] at is; cases is

/-! # Tables that the dynamic section names -/

/-- Either no tag speaks of the table, or three do: its address, its size and the size of a row. For the PLT's relocations the last one is their kind. -/
def Whole (ts : Tags) (address size unit value : Nat) : Prop :=
  (ts.lookup address = none ∧ ts.lookup size = none ∧ ts.lookup unit = none) ∨ ∃ p n, ts.lookup address = some p ∧ ts.lookup size = some n ∧ ts.lookup unit = some value

/-- The bytes of the table are in the file, and it has whole rows. -/
def Fits (b : ByteArray) (ts : Tags) (address size row : Nat) : Prop := ∀ p n, ts.lookup address = some p → ts.lookup size = some n →
  n % row = 0 ∧ (Mapping.mapRange (segments_ b) b.size p n).isSome

theorem table_there {ts : Tags} {address size unit row : Nat} (whole : Whole ts address size unit row) (fits : Fits b ts address size row) :
    ∃ t, table b (segments_ b) ts address size unit row = .ok t := by
  unfold table
  rcases whole with ⟨x,y,z⟩ | ⟨p,n,x,y,z⟩
  · simp only [x,y,z]; exact ⟨_,rfl⟩
  · obtain ⟨rows,there⟩ := fits p n x y
    obtain ⟨off,is⟩ := Option.isSome_iff_exists.mp there
    simp only [x,y,z,is,need,rows,beq_self_eq_true,Bool.and_true,ite_true,bind,Except.bind]
    exact ⟨_,rfl⟩

theorem jumps_there {ts : Tags} {direct : Option Table} (whole : Whole ts 23 2 20 7) (fits : Fits b ts 23 2 24) : ∃ t, jumps b (segments_ b) ts direct = .ok t := by
  unfold jumps
  rcases whole with ⟨x,y,z⟩ | ⟨p,n,x,y,z⟩
  · simp only [x,y,z]; exact ⟨_,rfl⟩
  · obtain ⟨-,there⟩ := fits p n x y
    obtain ⟨off,is⟩ := Option.isSome_iff_exists.mp there
    rw [x,y,z]
    cases n with
    | zero => exact ⟨_,rfl⟩
    | succ n => simp only [is]; exact ⟨_,rfl⟩

/-- **A file with a dynamic section is accepted**, if each table that it names is there as a whole and the loader changes no byte twice. -/
theorem accepted {ts : Tags} {d : Mapping.Segment}
    (first : b.size ≥ 64 ∧ (∀ i < 7, bytes b i = [0x7f,0x45,0x4c,0x46,2,1,1][i]!) ∧ Elf.number b 18 2 = 62 ∧ Elf.number b 54 2 = 56)
    (heads : Elf.number b 32 8+56*Elf.number b 56 2 ≤ b.size) (layout : Mapping.layoutOk (segments_ b) b.size = true)
    (dynamic : (segments_ b).filter (·.kind == 2) = [d] ∧ Mapping.mapRange (segments_ b) b.size d.vaddr d.filesz = some d.offset ∧ directory .x86 b d = .ok ts)
    (main : Whole ts 7 8 9 24 ∧ Fits b ts 7 8 24) (relr : Whole ts 36 35 37 8 ∧ Fits b ts 36 35 8) (plt : Whole ts 23 2 20 7 ∧ Fits b ts 23 2 24)
    (packed : ∀ t, table b (segments_ b) ts 36 35 37 8 = .ok t → ∃ sites, readIncremental (payload b t) = some sites ∧
      ∀ p ∈ sites, (Mapping.mapRange (segments_ b) b.size p 8).isSome)
    (versions : ∃ r, names Elf.number b (segments_ b) ts = .ok r)
    (sections : Elf.number b 40 8 = 0 ∨ Elf.number b 40 8+64*Machine.x86.format.sectionCount b ≤ b.size)
    (apart : ∀ p : Parts b none, p.tags = ts → (p.view.writes b).Pairwise (fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) ∧ ∀ w ∈ p.view.writes b, 0 < w.2) :
    ∃ f, Meaning.File.open b none = .ok f ∧ f.view.tags = ts ∧ f.view.segments = segments_ b := by
  obtain ⟨one,place,led⟩ := dynamic
  obtain ⟨t,t_⟩ := table_there relr.1 relr.2
  obtain ⟨m,m_⟩ := table_there main.1 main.2
  obtain ⟨j,j_⟩ := jumps_there (direct := none) plt.1 plt.2
  obtain ⟨sites,words,there⟩ := packed t t_
  obtain ⟨⟨v,o,w⟩,names_⟩ := versions
  let p : Parts b none := ⟨ts,none,t,m,j,sites,v,o,w,first,heads,layout,.inl ⟨d,one,rfl,place,led,rfl⟩,t_,words,there,m_,j_,names_,sections⟩
  obtain ⟨clear_,some_⟩ := apart p rfl
  obtain ⟨f,run,is⟩ := p.opened clear_ some_
  exact ⟨f,run,by rw [is]; rfl,by rw [is]; rfl⟩

#print axioms Parts.opened
#print axioms accepted
#print axioms table_there
#print axioms jumps_there
end SystemLink.View
