import ShortRequestsProofs
import ShortStartProofs

/-! Both descriptions read the same names and versions from a library of the link. The Lean linker goes by the section headers and the short description by the
dynamic section, as the loader does, so `Directed` says that these agree. -/
namespace Short
open SystemLink (SharedFile SharedSymbol)
open Relr.Elf.Objects (FileInfo)
open Relr.Elf (Format)
open CoreLink (letters ofLetters bind_ok)

variable {b : ByteArray}

/-- A row of the dynamic symbol table, as the Lean linker reads it. -/
structure LibraryRow (b : ByteArray) (st strings : Relr.Elf.Objects.Section) (i : Nat) (y : Relr.Elf.Objects.Symbol) : Prop where
  name : Relr.Elf.Objects.nameAt b strings (num b (st.start+24*i) 4) = .ok y.name
  info : y.info = num b (st.start+24*i+4) 1
  other : y.other = num b (st.start+24*i+5) 1
  sect : y.sect = num b (st.start+24*i+6) 2
  value : y.value = num b (st.start+24*i+8) 8
  size : y.size = num b (st.start+24*i+16) 8

/-- What reading the tables of a library establishes. -/
structure LibraryTables (b : ByteArray) (f : FileInfo) (st strings : Relr.Elf.Objects.Section) : Prop where
  sections : f.sections = (Array.range (readSections b).size).map (row b)
  one : f.sections.filter (·.kind == 11) = #[st]
  texts : f.sections[st.link]? = some strings
  size : f.symbols.size = st.size/24
  rows : ∀ (i : Nat) (y : Relr.Elf.Objects.Symbol), f.symbols[i]? = some y → LibraryRow b st strings i y

theorem library_tables {f : FileInfo} (ok : Format.readInfo {} 3 62 b 11 = .ok f) : ∃ st strings, LibraryTables b f st strings := by
  unfold Format.readInfo at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,counted,ok⟩ := bind_ok.mp ok
  have counted := checked counted
  simp only [Bool.and_eq_true,decide_eq_true_eq] at counted
  obtain ⟨⟨⟨some_,_⟩,_⟩,_⟩ := counted
  have count := sections_count some_
  rw [count] at ok
  have no : ¬((3 : Nat) == 1) = true := by decide
  rw [ite_eq_right no] at ok
  have place : ∀ i : Nat, Format.readSection {} b i (Format.sections {} b+i*Format.section_ {}) = row b i := fun i => by
    unfold row Format.sections
    rw [usual_address]
    rfl
  rw [show (fun i : Nat => Format.readSection {} b i (Format.sections {} b+i*Format.section_ {})) = row b from funext place] at ok
  rw [ite_eq_right no] at ok
  generalize one : ((Array.range (readSections b).size).map (row b)).filter (·.kind == 11) = a at ok
  obtain ⟨l⟩ := a
  match l,one,ok with
  | [],_,ok => cases ok
  | _::_::_,_,ok => cases ok
  | [st],one,ok =>
    rw [singled] at ok
    generalize at_ : ((Array.range (readSections b).size).map (row b))[st.link]? = q at ok
    cases q with
    | none => cases ok
    | some strings =>
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨ys,rows,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨len,each⟩ := array_mapM_ok rows
      refine ⟨st,strings,rfl,one,at_,by simpa [Format.symbol] using len,fun i y hy => ?_⟩
      have lt : i < st.size/24 := by
        have := (Array.getElem?_eq_some_iff.mp hy).1
        simpa [len,Format.symbol] using this
      obtain ⟨z,hz,read⟩ := each i i (by simp [Format.symbol,lt])
      cases hz.symm.trans hy
      rw [readSymbol_parts,show Format.symbol {} = 24 from rfl] at read
      dsimp only at read
      rw [ite_eq_left (show (!(3 : Nat) == 1) = true by decide)] at read
      obtain ⟨_,same,read⟩ := bind_ok.mp read; cases same
      obtain ⟨name,named,read⟩ := bind_ok.mp read
      cases read
      exact ⟨named,rfl,rfl,rfl,rfl,rfl⟩

/-- A table of the file at `start`, which is at address `a` in memory. -/
def Lies (b : ByteArray) (a start size : Nat) : Prop := ∀ d, d < size → stored b (a+d) = start+d

theorem Lies.number {a start size : Nat} (h : Lies b a start size) {d n : Nat} (lt : d < size) : numberAt b (a+d) n = num b (start+d) n := by
  unfold numberAt
  rw [h d lt]

/-- The tables that the section headers name are those of the dynamic section. -/
structure Directed (b : ByteArray) (f : FileInfo) (st strings : Relr.Elf.Objects.Section) : Prop where
  rows : Lies b ((tag b 6).getD 0) st.start st.size
  names : stored b ((tag b 5).getD 0) = strings.start
  /-- The dynamic section uses the same table of names. -/
  same : ∀ d ∈ f.sections.toList.find? (·.kind == 6), ∀ t ∈ f.sections[d.link]?, t.start = strings.start
  numbers : match f.sections.toList.find? (·.kind == 0x6fffffff) with
    | none => tag b 0x6ffffff0 = none
    | some v => ∃ a, tag b 0x6ffffff0 = some a ∧ Lies b a v.start v.size
  needs : match f.sections.toList.find? (·.kind == 0x6ffffffe) with
    | none => tag b 0x6ffffffe = none
    | some v => ∃ a, tag b 0x6ffffffe = some a ∧ (tag b 0x6fffffff).getD 0 = v.info ∧ Lies b a v.start v.size
  defs : match f.sections.toList.find? (·.kind == 0x6ffffffd) with
    | none => tag b 0x6ffffffc = none
    | some v => ∃ a, tag b 0x6ffffffc = some a ∧ (tag b 0x6ffffffd).getD 0 = v.info ∧ Lies b a v.start v.size

/-- Names are the same, however they are found. -/
theorem nameText_string {strings : Relr.Elf.Objects.Section} (names : stored b ((tag b 5).getD 0) = strings.start) {i : Nat} {s : String}
    (ok : SystemLink.nameText b strings i = .ok s) : letters s = string b i := by
  unfold SystemLink.nameText at ok
  obtain ⟨cs,read,ok⟩ := bind_ok.mp ok
  cases ok
  have text_ := stringAt_text (show Relr.Elf.Objects.stringAt b (strings.start+i) (strings.start+strings.size) = .ok cs from read)
  unfold string
  rw [names,← text_]
  exact CoreLink.letters_exact fun c mem => by rw [text_] at mem; exact text_small _ _ c mem

/-! ## Versions -/

/-- A version as the Lean linker keeps it: its number and name. -/
def NumberedAs (b : ByteArray) (e : Nat × String) (number name : Nat) : Prop := e.1 = numberAt b number 2 % 2^15 ∧ letters e.2 = string b (numberAt b name 4)

/-- Two lists agree, element by element. -/
inductive Agree {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Agree R [] []
  | cons {a b as bs} : R a b → Agree R as bs → Agree R (a :: as) (b :: bs)

theorem Agree.append {α β : Type} {R : α → β → Prop} {as cs : List α} {bs ds : List β} (h : Agree R as bs) (k : Agree R cs ds) : Agree R (as++cs) (bs++ds) := by
  induction h with
  | nil => exact k
  | cons r _ ih => exact .cons r ih

theorem Agree.mem_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Agree R as bs) {a : α} (mem : a ∈ as) : ∃ x ∈ bs, R a x := by
  induction h with
  | nil => cases mem
  | cons r _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self ..,r⟩
    · obtain ⟨x,mx,r⟩ := ih mem; exact ⟨x,List.mem_cons_of_mem _ mx,r⟩

theorem Agree.mem_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Agree R as bs) {x : β} (mem : x ∈ bs) : ∃ a ∈ as, R a x := by
  induction h with
  | nil => cases mem
  | cons r _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self ..,r⟩
    · obtain ⟨a,ma,r⟩ := ih mem; exact ⟨a,List.mem_cons_of_mem _ ma,r⟩

private theorem required {t : Bool} {s : String} {u : Unit} (h : CoreLink.require t s = .ok u) : t = true := CoreLink.require_ok.mp h

/-- The records of DT_VERDEF. -/
theorem defs_agree {strings : Relr.Elf.Objects.Section} (names : stored b ((tag b 5).getD 0) = strings.start) {a0 start size : Nat} (lies : Lies b a0 start size) :
    ∀ (count e : Nat) (out all : List (Nat × String)), SystemLink.versionDefsFrom (SystemLink.Machine.read .x86) b strings (start+size) count (start+e) out = .ok all →
      ∃ new, all = new.reverse++out ∧ Agree (fun x a => NumberedAs b x (a+4) (a+numberAt b (a+12) 4)) new (chained b 16 count (a0+e))
  | 0, _, out, all, ok => by cases ok; exact ⟨[],rfl,.nil⟩
  | count+1, e, out, all, ok => by
    unfold SystemLink.versionDefsFrom at ok
    simp only [machine_read] at ok
    obtain ⟨_,head,ok⟩ := bind_ok.mp ok
    obtain ⟨_,aux,ok⟩ := bind_ok.mp ok
    obtain ⟨name,named,ok⟩ := bind_ok.mp ok
    have head := of_decide_eq_true (required head)
    have aux := of_decide_eq_true (required aux)
    have at_ : ∀ k n, k < 20 → numberAt b (a0+e+k) n = num b (start+e+k) n := fun k n lt => by
      rw [Nat.add_assoc,lies.number (by omega),Nat.add_assoc]
    have inner : numberAt b (a0+e+num b (start+e+12) 4) 4 = num b (start+e+num b (start+e+12) 4) 4 := by
      rw [Nat.add_assoc a0 e,lies.number (by omega),← Nat.add_assoc start e]
    have this : NumberedAs b (num b (start+e+4) 2 % 0x8000,name) (a0+e+4) (a0+e+numberAt b (a0+e+12) 4) := by
      constructor
      · rw [at_ 4 2 (by decide)]
      · rw [at_ 12 4 (by decide),inner]; exact nameText_string names named
    rw [chained,at_ 16 4 (by decide)]
    by_cases zero : num b (start+e+16) 4 = 0
    · simp only [zero,beq_self_eq_true,ite_true] at ok ⊢
      cases ok
      exact ⟨[_],rfl,.cons this .nil⟩
    · rw [ite_eq_right (by simpa using zero)] at ok ⊢
      rw [Nat.add_assoc] at ok ⊢
      obtain ⟨new,same,agree⟩ := defs_agree names lies count _ _ _ ok
      exact ⟨_ :: new,by rw [same]; simp,.cons this agree⟩

/-- The versions that one record of DT_VERNEED asks for. -/
theorem asks_agree {strings : Relr.Elf.Objects.Section} (names : stored b ((tag b 5).getD 0) = strings.start) {a0 start size : Nat} (lies : Lies b a0 start size) :
    ∀ (count e : Nat) (out all : List (Nat × String)), SystemLink.versionAsksFrom (SystemLink.Machine.read .x86) b strings (start+size) count (start+e) out = .ok all →
      ∃ new, all = new.reverse++out ∧ Agree (fun x q => NumberedAs b x (q+6) (q+8)) new (chained b 12 count (a0+e))
  | 0, _, out, all, ok => by cases ok; exact ⟨[],rfl,.nil⟩
  | count+1, e, out, all, ok => by
    unfold SystemLink.versionAsksFrom at ok
    simp only [machine_read] at ok
    obtain ⟨_,head,ok⟩ := bind_ok.mp ok
    obtain ⟨name,named,ok⟩ := bind_ok.mp ok
    have head := of_decide_eq_true (required head)
    have at_ : ∀ k n, k < 16 → numberAt b (a0+e+k) n = num b (start+e+k) n := fun k n lt => by
      rw [Nat.add_assoc,lies.number (by omega),Nat.add_assoc]
    have this : NumberedAs b (num b (start+e+6) 2 % 0x8000,name) (a0+e+6) (a0+e+8) := by
      constructor
      · rw [at_ 6 2 (by decide)]
      · rw [at_ 8 4 (by decide)]; exact nameText_string names named
    rw [chained,at_ 12 4 (by decide)]
    by_cases zero : num b (start+e+12) 4 = 0
    · simp only [zero,beq_self_eq_true,ite_true] at ok ⊢
      cases ok
      exact ⟨[_],rfl,.cons this .nil⟩
    · rw [ite_eq_right (by simpa using zero)] at ok ⊢
      rw [Nat.add_assoc] at ok ⊢
      obtain ⟨new,same,agree⟩ := asks_agree names lies count _ _ _ ok
      exact ⟨_ :: new,by rw [same]; simp,.cons this agree⟩

/-- All records of DT_VERNEED. -/
theorem needs_agree {strings : Relr.Elf.Objects.Section} (names : stored b ((tag b 5).getD 0) = strings.start) {a0 start size : Nat} (lies : Lies b a0 start size) :
    ∀ (count e : Nat) (out all : List (Nat × String)), SystemLink.versionNeedsFrom (SystemLink.Machine.read .x86) b strings (start+size) count (start+e) out = .ok all →
      ∃ new, all = new.reverse++out ∧ Agree (fun x q => NumberedAs b x (q+6) (q+8)) new ((chained b 12 count (a0+e)).flatMap (neededBy b))
  | 0, _, out, all, ok => by cases ok; exact ⟨[],rfl,.nil⟩
  | count+1, e, out, all, ok => by
    unfold SystemLink.versionNeedsFrom at ok
    simp only [machine_read] at ok
    obtain ⟨_,head,ok⟩ := bind_ok.mp ok
    obtain ⟨mid,inner,ok⟩ := bind_ok.mp ok
    have head := of_decide_eq_true (required head)
    have at_ : ∀ k n, k < 16 → numberAt b (a0+e+k) n = num b (start+e+k) n := fun k n lt => by
      rw [Nat.add_assoc,lies.number (by omega),Nat.add_assoc]
    rw [Nat.add_assoc start e (num b (start+e+8) 4)] at inner
    obtain ⟨here,rfl,agree⟩ := asks_agree names lies _ _ _ _ inner
    have agree : Agree (fun x q => NumberedAs b x (q+6) (q+8)) here (neededBy b (a0+e)) := by
      unfold neededBy
      rw [at_ 2 2 (by decide),at_ 8 4 (by decide),Nat.add_assoc a0 e]
      exact agree
    rw [chained,at_ 12 4 (by decide)]
    by_cases zero : num b (start+e+12) 4 = 0
    · simp only [zero,beq_self_eq_true,ite_true] at ok ⊢
      cases ok
      exact ⟨here,rfl,by simpa using agree⟩
    · rw [ite_eq_right (by simpa using zero)] at ok ⊢
      rw [Nat.add_assoc] at ok ⊢
      obtain ⟨new,same,rest⟩ := needs_agree names lies count _ _ _ ok
      exact ⟨here++new,by rw [same]; simp,by rw [List.flatMap_cons]; exact agree.append rest⟩

/-! ## Rows -/

theorem filterMapM_ok {α β : Type} {g : α → CoreLink.Result (Option β)} : ∀ {xs : List α} {ys : List β}, xs.filterMapM g = .ok ys →
    (∀ y ∈ ys, ∃ x ∈ xs, g x = .ok (some y)) ∧ ∀ x ∈ xs, ∃ o, g x = .ok o ∧ ∀ y ∈ o, y ∈ ys
  | [], ys, ok => by
    rw [List.filterMapM_nil] at ok
    cases ok
    simp
  | x :: xs, ys, ok => by
    rw [List.filterMapM_cons] at ok
    obtain ⟨o,first,ok⟩ := bind_ok.mp ok
    cases o with
    | none =>
      obtain ⟨left,right⟩ := filterMapM_ok ok
      refine ⟨fun y mem => ?_,fun z mem => ?_⟩
      · obtain ⟨z,mz,h⟩ := left y mem; exact ⟨z,List.mem_cons_of_mem _ mz,h⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨none,first,by simp⟩
        · exact right z mem
    | some w =>
      obtain ⟨ws,rest,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨left,right⟩ := filterMapM_ok rest
      refine ⟨fun y mem => ?_,fun z mem => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨x,List.mem_cons_self ..,first⟩
        · obtain ⟨z,mz,h⟩ := left y mem; exact ⟨z,List.mem_cons_of_mem _ mz,h⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨some w,first,by simp⟩
        · obtain ⟨o,h,all⟩ := right z mem; exact ⟨o,h,fun y my => List.mem_cons_of_mem _ (all y my)⟩

/-- A row of the short description and a symbol of the Lean linker say the same. -/
structure SameShared (r : NameRow) (y : SharedSymbol) : Prop where
  name : letters y.name = r.name
  bind : y.binding = r.bind
  kind : y.kind = r.kind
  visibility : y.visibility = r.visibility
  defined : y.defined = true ↔ r.place ≠ 0
  absolute : y.absolute = true ↔ r.place = 0xfff1
  value : y.value = r.value
  size : y.size = r.size
  hidden : y.hidden = r.hidden
  version : y.version.map letters = r.version.map (·.2)

/-- A row that no other file can use: it is local, a hidden definition, has no version although it is defined, or only stands for the version of its name. -/
def Private (r : NameRow) : Prop := r.bind = 0 ∨ r.place ≠ 0 ∧ (r.visibility = 1 ∨ r.visibility = 2) ∨ r.place ≠ 0 ∧ r.number = 0 ∨ r.place = 0xfff1 ∧ r.kind = 1 ∧ r.size = 0 ∧ r.version.map (·.2) = some r.name

/-- The attributes of a row, without its version. -/
theorem row_same {f : FileInfo} {st strings : Relr.Elf.Objects.Section} (t : LibraryTables b f st strings) (p : Directed b f st strings) {i : Nat} (lt : i < f.symbols.size) :
    let y := f.symbols[i]!
    let r := nameRow b i
    r.name = y.name ∧ r.bind = y.binding ∧ r.kind = y.kind ∧ r.visibility = y.other % 4 ∧ r.place = y.sect ∧ r.value = y.value ∧ r.size = y.size := by
  have at_ : f.symbols[i]? = some f.symbols[i]! := by rw [getElem!_pos f.symbols i lt]; exact Array.getElem?_eq_getElem lt
  have r := t.rows i _ at_
  have inside : 24*i < st.size := by have := t.size; omega
  have text_ : text b (strings.start+num b (st.start+24*i) 4) = f.symbols[i]!.name := (stringAt_text r.name).symm
  unfold nameRow
  simp only [p.rows _ inside]
  refine ⟨?_,?_,?_,?_,r.sect.symm,r.value.symm,r.size.symm⟩
  · unfold string
    rw [p.names]; exact text_
  · rw [Relr.Elf.Objects.Symbol.binding,r.info,byte_num]
  · rw [Relr.Elf.Objects.Symbol.kind,r.info,byte_num]
  · rw [r.other,byte_num]

/-- What reading the versions and symbols of a library establishes. -/
structure ReadContents (b : ByteArray) (f : FileInfo) (ys : Array SharedSymbol) (own : List String) : Prop where
  made : ∃ defs needs, (∀ e ∈ defs, ∃ t ∈ versions b, t.library = none ∧ e.1 = t.number ∧ letters e.2 = t.version.2) ∧
    (∀ t ∈ versions b, t.library = none → ∃ e ∈ defs, e.1 = t.number ∧ letters e.2 = t.version.2) ∧
    (∀ e ∈ needs, ∃ t ∈ versions b, t.library ≠ none ∧ e.1 = t.number ∧ letters e.2 = t.version.2) ∧
    (∀ t ∈ versions b, t.library ≠ none → ∃ e ∈ needs, e.1 = t.number ∧ letters e.2 = t.version.2) ∧ own = defs.map (·.2) ∧
    (∀ v ∈ f.sections.toList.find? (·.kind == 0x6fffffff), v.size = 2*f.symbols.size) ∧
    (List.range f.symbols.size).tail.filterMapM (SharedFile.symbolAt .x86 b f defs needs (f.sections.toList.find? (·.kind == 0x6fffffff))) = .ok ys.toList

-- Keep version lookups and byte reads folded when comparing row fields.
attribute [local irreducible] versions string numberAt tag

theorem contents_read {f : FileInfo} {st strings : Relr.Elf.Objects.Section} (p : Directed b f st strings) {ys : Array SharedSymbol} {own : List String}
    (ok : SharedFile.contents .x86 b f = .ok (ys,own)) : ReadContents b f ys own := by
  unfold SharedFile.contents at ok
  dsimp only at ok
  cases dyn : f.sections.toList.find? (·.kind == 6) with
  | none => rw [dyn] at ok; cases ok
  | some d =>
  rw [dyn] at ok
  cases texts : f.sections[d.link]? with
  | none => simp only [texts] at ok; cases ok
  | some strings' =>
  simp only [texts] at ok
  have names : stored b ((tag b 5).getD 0) = strings'.start := by rw [p.names,p.same d dyn strings' texts]
  obtain ⟨defs,d1,ok⟩ := bind_ok.mp ok
  obtain ⟨needs,n1,ok⟩ := bind_ok.mp ok
  obtain ⟨_,sized,ok⟩ := bind_ok.mp ok
  obtain ⟨zs,rows,ok⟩ := bind_ok.mp ok
  cases ok
  have sized := required sized
  have defs_ : Agree (fun x a => NumberedAs b x (a+4) (a+numberAt b (a+12) 4)) defs.reverse (versionTable b 0x6ffffffc 16) := by
    have place := p.defs
    cases found : f.sections.toList.find? (·.kind == 0x6ffffffd) with
    | none =>
      rw [found] at d1 place
      cases d1
      unfold versionTable
      rw [place]; exact .nil
    | some s =>
      rw [found] at d1 place
      obtain ⟨a,at_,count,lies⟩ := place
      have read : SystemLink.versionDefsFrom (SystemLink.Machine.read .x86) b strings' (s.start+s.size) s.info (s.start+0) [] = .ok defs := d1
      obtain ⟨new,rfl,agree⟩ := defs_agree names lies _ _ _ _ read
      unfold versionTable
      rw [at_,Option.elim,show 0x6ffffffc+1 = 0x6ffffffd from rfl,count]
      simpa using agree
  have needs_ : Agree (fun x q => NumberedAs b x (q+6) (q+8)) needs.reverse ((versionTable b 0x6ffffffe 12).flatMap (neededBy b)) := by
    have place := p.needs
    cases found : f.sections.toList.find? (·.kind == 0x6ffffffe) with
    | none =>
      rw [found] at n1 place
      cases n1
      unfold versionTable
      rw [place]; exact .nil
    | some s =>
      rw [found] at n1 place
      obtain ⟨a,at_,count,lies⟩ := place
      have read : SystemLink.versionNeedsFrom (SystemLink.Machine.read .x86) b strings' (s.start+s.size) s.info (s.start+0) [] = .ok needs := n1
      obtain ⟨new,rfl,agree⟩ := needs_agree names lies _ _ _ _ read
      unfold versionTable
      rw [at_,Option.elim,show 0x6ffffffe+1 = 0x6fffffff from rfl,count]
      simpa using agree
  have split_ : ∀ t, t ∈ versions b ↔ (∃ a ∈ versionTable b 0x6ffffffe 12, ∃ q ∈ neededBy b a,
      (⟨numberAt b (q+6) 2 % 2^15,(numberAt b q 4,string b (numberAt b (q+8) 4)),some (string b (numberAt b (a+4) 4)),numberAt b (q+4) 2⟩ : Tagged) = t) ∨
      ∃ a ∈ versionTable b 0x6ffffffc 16, (⟨numberAt b (a+4) 2 % 2^15,(numberAt b (a+8) 4,string b (numberAt b (a+numberAt b (a+12) 4) 4)),none,numberAt b (a+2) 2⟩ : Tagged) = t := by
    intro t
    unfold versions
    simp only [List.mem_append,List.mem_flatMap,List.mem_map]
  refine ⟨defs,needs,fun e mem => ?_,fun t mem lib => ?_,fun e mem => ?_,fun t mem lib => ?_,rfl,fun v mem => ?_,rows⟩
  · obtain ⟨a,ma,same⟩ := defs_.mem_left (List.mem_reverse.mpr mem)
    exact ⟨_,(split_ _).mpr (.inr ⟨a,ma,rfl⟩),rfl,same.1,same.2⟩
  · rcases (split_ t).mp mem with ⟨a,_,q,_,rfl⟩ | ⟨a,ma,rfl⟩
    · cases lib
    · obtain ⟨e,me,same⟩ := defs_.mem_right ma
      exact ⟨e,List.mem_reverse.mp me,same.1,same.2⟩
  · obtain ⟨q,mq,same⟩ := needs_.mem_left (List.mem_reverse.mpr mem)
    obtain ⟨a,ma,mq⟩ := List.mem_flatMap.mp mq
    exact ⟨_,(split_ _).mpr (.inl ⟨a,ma,q,mq,rfl⟩),by simp,same.1,same.2⟩
  · rcases (split_ t).mp mem with ⟨a,ma,q,mq,rfl⟩ | ⟨a,_,rfl⟩
    · obtain ⟨e,me,same⟩ := needs_.mem_right (List.mem_flatMap.mpr ⟨a,ma,mq⟩)
      exact ⟨e,List.mem_reverse.mp me,same.1,same.2⟩
    · exact absurd rfl lib
  · rw [show f.sections.toList.find? (·.kind == 0x6fffffff) = some v from mem] at sized
    simp only [Option.all_some,Bool.and_eq_true,beq_iff_eq] at sized
    exact sized.1

private theorem lookup_none : ∀ {l : List (Nat × String)} {w : Nat}, l.lookup w = none → ∀ e ∈ l, e.1 ≠ w
  | [], _, _, _, no => by cases no
  | (u,x) :: l, w, none_, e, mem => by
    rw [List.lookup_cons] at none_
    by_cases same : w = u
    · subst same; simp at none_
    · rw [show (w == u) = false from beq_eq_false_iff_ne.mpr same] at none_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun h => same h.symm
      · exact lookup_none none_ e mem

/-- Row `i` of a library: the Lean linker has a symbol for it exactly if others can use it, and both say the same. -/
theorem row_read {f : FileInfo} {st strings : Relr.Elf.Objects.Section} (t : LibraryTables b f st strings) (p : Directed b f st strings)
    (once : ((versions b).map (·.number)).Nodup) {i : Nat} (lt : i < f.symbols.size)
    (asks : (nameRow b i).place = 0 → ∀ u ∈ versions b, u.number = (nameRow b i).number → u.library ≠ none) {defs needs : List (Nat × String)}
    (d1 : ∀ e ∈ defs, ∃ u ∈ versions b, u.library = none ∧ e.1 = u.number ∧ letters e.2 = u.version.2)
    (n1 : ∀ e ∈ needs, ∃ u ∈ versions b, u.library ≠ none ∧ e.1 = u.number ∧ letters e.2 = u.version.2)
    (n2 : ∀ u ∈ versions b, u.library ≠ none → ∃ e ∈ needs, e.1 = u.number ∧ letters e.2 = u.version.2)
    (sized : ∀ v ∈ f.sections.toList.find? (·.kind == 0x6fffffff), v.size = 2*f.symbols.size) {o : Option SharedSymbol}
    (ok : SharedFile.symbolAt .x86 b f defs needs (f.sections.toList.find? (·.kind == 0x6fffffff)) i = .ok o) :
    (∀ y ∈ o, SameShared (nameRow b i) y ∧ ¬Private (nameRow b i)) ∧ (o = none → Private (nameRow b i)) := by
  obtain ⟨name,bind,kind,visibility,place,value,size⟩ := row_same t p lt
  have small : ∀ c ∈ (nameRow b i).name, c < 256 := fun c mem => by unfold nameRow string at mem; exact text_small _ _ c mem
  -- The word of DT_VERSYM.
  have word : ∃ raw, raw = ((f.sections.toList.find? (·.kind == 0x6fffffff)).map fun v => SystemLink.Machine.read .x86 b (v.start+2*i) 2).getD 1 ∧
      (nameRow b i).number = raw % 2^15 ∧ (nameRow b i).hidden = decide (2^15 ≤ raw) := by
    refine ⟨_,rfl,?_⟩
    have here := p.numbers
    cases found : f.sections.toList.find? (·.kind == 0x6fffffff) with
    | none => rw [found] at here; unfold nameRow; simp only [here,Option.elim,Option.map_none,Option.getD_none]; exact ⟨trivial,by decide⟩
    | some v =>
      rw [found] at here
      obtain ⟨a,at_,lies⟩ := here
      have := sized v found
      unfold nameRow
      simp only [at_,Option.elim,Option.map_some,Option.getD_some,machine_read,lies.number (show 2*i < v.size by omega)]
      exact ⟨trivial,trivial⟩
  obtain ⟨raw,same_,number,hidden⟩ := word
  have shape : (nameRow b i).version = if (nameRow b i).number < 2 then none else ((versions b).find? (·.number == (nameRow b i).number)).map (·.version) := by unfold nameRow; rfl
  unfold SharedFile.symbolAt at ok
  dsimp only at ok
  rw [← same_] at ok
  generalize nameRow b i = r at *
  generalize f.symbols[i]! = y at *
  split at ok
  · rename_i local_
    cases ok
    have : y.binding = 0 := by simpa [show (SystemLink.Machine.x86 == SystemLink.Machine.sparc) = false from rfl] using local_
    exact ⟨by simp,fun _ => .inl (bind.trans this)⟩
  rename_i global
  have global : y.binding ≠ 0 := by simpa [show (SystemLink.Machine.x86 == SystemLink.Machine.sparc) = false from rfl] using global
  split at ok
  · rename_i veiled
    cases ok
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at veiled
    exact ⟨by simp,fun _ => .inr (.inl ⟨by rw [place]; exact veiled.1,by rw [visibility]; exact veiled.2⟩)⟩
  rename_i seen
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,not_and] at seen
  split at ok
  · rename_i lost
    cases ok
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at lost
    exact ⟨by simp,fun _ => .inr (.inr (.inl ⟨by rw [place]; exact lost.1,number.trans lost.2⟩))⟩
  rename_i numbered
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,not_and] at numbered
  obtain ⟨_,known,ok⟩ := bind_ok.mp ok
  have known := required known
  generalize ver : (if raw % 0x8000 ≤ 1 then none else (if (y.sect != 0) = true then defs else needs).lookup (raw % 0x8000)) = version at ok known
  have version_ : version.map letters = r.version.map (·.2) := by
    rw [shape,number]
    by_cases low : raw % 0x8000 ≤ 1
    · rw [ite_eq_left low] at ver
      subst ver
      rw [ite_eq_left (show raw % 2^15 < 2 from Nat.lt_succ_of_le low)]; rfl
    · rw [ite_eq_right low] at ver
      rw [ite_eq_right (show ¬raw % 2^15 < 2 from fun h => low (Nat.le_of_lt_succ h))]
      have hit : ∀ {n : String}, version = some n → (∃ u ∈ versions b, raw % 0x8000 = u.number ∧ letters n = u.version.2) →
          version.map letters = (((versions b).find? (·.number == raw % 2^15)).map (·.version)).map (·.2) := by
        rintro n rfl ⟨u,mu,num_,text_⟩
        have : (versions b).find? (·.number == raw % 2^15) = some u := by
          rw [show raw % 2^15 = u.number from num_]; exact find_number once mu
        rw [this]; exact congrArg some text_
      by_cases defined : y.sect = 0
      · rw [ite_eq_right (by simp [defined])] at ver
        cases found : needs.lookup (raw % 0x8000) with
        | some n =>
          rw [found] at ver
          obtain ⟨u,mu,_,a,c⟩ := n1 _ (lookup_mem found)
          exact hit ver.symm ⟨u,mu,a,c⟩
        | none =>
          rw [found] at ver
          subst ver
          cases other : (versions b).find? (·.number == raw % 2^15) with
          | none => rfl
          | some u =>
            have mu := List.mem_of_find?_eq_some other
            have same : u.number = raw % 2^15 := by simpa using List.find?_some other
            obtain ⟨e,me,a,_⟩ := n2 u mu (asks (place.trans defined) u mu (same.trans number.symm))
            exact absurd (a.trans same) (lookup_none found e me)
      · rw [ite_eq_left (by simp [defined])] at ver
        cases found : defs.lookup (raw % 0x8000) with
        | some n =>
          rw [found] at ver
          obtain ⟨u,mu,_,a,c⟩ := d1 _ (lookup_mem found)
          exact hit ver.symm ⟨u,mu,a,c⟩
        | none =>
          rw [found] at ver
          subst ver
          simp [low,defined] at known
  have marks : version = some (ofLetters y.name) ↔ r.version.map (·.2) = some r.name := by
    rw [← version_,name]
    have exact_ : letters (ofLetters y.name) = y.name := CoreLink.letters_exact (by rw [← name]; exact small)
    constructor
    · rintro rfl; simp [exact_]
    · intro h
      obtain ⟨n,rfl,same⟩ := Option.map_eq_some_iff.mp h
      exact congrArg some (ascii_inj (a := n) (b := ofLetters y.name) (same.trans exact_.symm))
  split at ok
  · rename_i mark
    cases ok
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at mark
    obtain ⟨⟨⟨⟨_,abs⟩,var⟩,zero⟩,vn⟩ := mark
    exact ⟨by simp,fun _ => .inr (.inr (.inr ⟨place.trans abs,kind.trans var,size.trans zero,marks.mp vn⟩))⟩
  · rename_i unmarked
    cases ok
    refine ⟨fun z mem => ?_,by simp⟩
    cases mem
    refine ⟨⟨?_,bind.symm,kind.symm,visibility.symm,by simp [place],by simp [place],value.symm,size.symm,by rw [hidden],version_⟩,?_⟩
    · rw [name]; exact CoreLink.letters_exact (by rw [← name]; exact small)
    · rintro (zero | ⟨some_,veiled⟩ | ⟨some_,none_⟩ | ⟨abs,var,zero,vn⟩)
      · exact global (bind.symm.trans zero)
      · exact seen (by rw [← place]; exact some_) (by rw [← visibility]; exact veiled)
      · exact numbered (by rw [← place]; exact some_) (number.symm.trans none_)
      · refine unmarked ?_
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
        exact ⟨⟨⟨⟨by rw [← place,abs]; decide,place.symm.trans abs⟩,kind.symm.trans var⟩,size.symm.trans zero⟩,marks.mpr vn⟩

/-- Both read the same names from a library: every symbol of the Lean linker is a row, and every row that others can use is a symbol. -/
theorem library_same {f : FileInfo} {st strings : Relr.Elf.Objects.Section} (t : LibraryTables b f st strings) (p : Directed b f st strings)
    (once : ((versions b).map (·.number)).Nodup)
    (asks : ∀ i < st.size/24, (nameRow b i).place = 0 → ∀ u ∈ versions b, u.number = (nameRow b i).number → u.library ≠ none)
    {ys : Array SharedSymbol} {own : List String} (ok : SharedFile.contents .x86 b f = .ok (ys,own)) :
    (∀ y ∈ ys, ∃ i, 0 < i ∧ i < st.size/24 ∧ SameShared (nameRow b i) y ∧ ¬Private (nameRow b i)) ∧
    (∀ i, 0 < i → i < st.size/24 → ¬Private (nameRow b i) → ∃ y ∈ ys, SameShared (nameRow b i) y) ∧
    ∀ n, n ∈ own.map letters ↔ ∃ u ∈ versions b, u.library = none ∧ u.version.2 = n := by
  obtain ⟨defs,needs,d1,d2,n1,n2,rfl,sized,rows⟩ := (contents_read p ok).made
  obtain ⟨left,right⟩ := filterMapM_ok rows
  have range : ∀ i, i ∈ (List.range f.symbols.size).tail ↔ 0 < i ∧ i < st.size/24 := by
    intro i
    rw [List.range_eq_range',List.tail_range',List.mem_range'_1,t.size]
    omega
  have read := fun (i : Nat) (lt : i < st.size/24) (o : Option SharedSymbol) => row_read (i := i) (o := o) t p once (by rw [t.size]; exact lt) (asks i lt) d1 n1 n2 sized
  refine ⟨fun y mem => ?_,fun i some_ lt open_ => ?_,fun n => ?_⟩
  · obtain ⟨i,mi,made⟩ := left y (Array.mem_toList_iff.mpr mem)
    obtain ⟨some_,lt⟩ := (range i).mp mi
    exact ⟨i,some_,lt,(read i lt _ made).1 y rfl⟩
  · obtain ⟨o,made,all⟩ := right i ((range i).mpr ⟨some_,lt⟩)
    obtain ⟨same,none_⟩ := read i lt _ made
    cases o with
    | none => exact absurd (none_ rfl) open_
    | some y => exact ⟨y,Array.mem_toList_iff.mp (all y rfl),(same y rfl).1⟩
  · simp only [List.map_map,List.mem_map,Function.comp]
    constructor
    · rintro ⟨e,me,rfl⟩
      obtain ⟨u,mu,lib,_,same⟩ := d1 e me
      exact ⟨u,mu,lib,same.symm⟩
    · rintro ⟨u,mu,lib,rfl⟩
      obtain ⟨e,me,_,same⟩ := d2 u mu lib
      exact ⟨e,me,same⟩

/-- The short description finds the same table of names by its kind. -/
theorem object_rows {f : FileInfo} {st strings : Relr.Elf.Objects.Section} (t : LibraryTables b f st strings) {o : Object} (bytes : o.bytes = b) :
    o.rows = (List.range (st.size/24)).map (nameRow b) := by
  have each : (readSections b).toList.map (fun s => (s.kind,s.size)) = f.sections.toList.map (fun s => (s.kind,s.size)) := by
    apply List.ext_getElem?
    intro i
    rw [t.sections]
    simp only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_map]
    by_cases lt : i < (readSections b).size
    · rw [ours_section lt,Array.getElem?_range,ite_eq_left lt]; rfl
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp; omega)]; rfl
  have found : ∀ {α : Type} (xs : List α) (k : α → Nat × Nat), ((xs.map k).find? (·.1 == 11)).map (·.2) = (xs.find? fun x => (k x).1 == 11).map fun x => (k x).2 := fun xs k => by
    rw [List.find?_map]; simp [Function.comp_def]
  have a := found (readSections b).toList (fun s => (s.kind,s.size))
  have c := found f.sections.toList (fun s => (s.kind,s.size))
  have first : f.sections.toList.find? (·.kind == 11) = some st := by
    rw [← List.head?_filter,← Array.toList_filter,t.one]; rfl
  rw [each,c,first] at a
  unfold Object.rows
  rw [bytes]
  cases h : (readSections b).toList.find? (·.kind == 11) with
  | none => rw [h] at a; cases a
  | some s =>
    rw [h] at a
    have : st.size = s.size := by simpa using a
    simp only [Option.elim,this]

end Short
