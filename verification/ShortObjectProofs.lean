import ShortObject
import SystemLinkOriginInput

/-! The short description reads objects as the Lean linker does. If `ObjectFile.decode` accepts a file for x86-64,
`readObject` finds the same sections, symbols, relocations and groups in it. -/
namespace Short
open Relr.Elf (Format)
open Relr.Elf.Objects (FileInfo)
open CoreLink (bind_ok require_ok letters ofLetters)

theorem byte_eq (b : ByteArray) (i : Nat) : Relr.Elf.bytes b i = byte b i := by
  unfold Relr.Elf.bytes byte
  split <;> rfl

theorem byte_small (b : ByteArray) (i : Nat) : byte b i < 256 := by
  unfold byte
  split
  · exact UInt8.toNat_lt _
  · decide

theorem num_eq (b : ByteArray) (p n : Nat) : Relr.Elf.number b p n = num b p n := by
  unfold Relr.Elf.number num Relr.Store.read
  rw [show (Relr.Elf.bytes b) = byte b from funext (byte_eq b)]
  induction List.range n with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,Relr.value,List.foldr_cons,ih]

theorem usual_number (b : ByteArray) (p n : Nat) : Format.number {} b p n = num b p n := num_eq b p n
theorem usual_address (b : ByteArray) (p : Nat) : Format.address {} b p = num b p 8 := num_eq b p 8

/-! ## Names -/

theorem byte_outside {b : ByteArray} {i : Nat} (h : b.size ≤ i) : byte b i = 0 := by
  unfold byte
  rw [dite_eq_right (by omega)]

theorem textIn_until {b : ByteArray} {last : Nat} (stop : byte b last = 0) : ∀ (n p : Nat), p ≤ last → last ≤ p+n →
    (∀ i, p ≤ i → i < last → byte b i ≠ 0) → textIn b n p = (List.range (last-p)).map fun j => byte b (p+j)
  | 0, p, le, lt, _ => by simp [textIn,show last-p = 0 by omega]
  | n+1, p, le, lt, solid => by
    unfold textIn
    by_cases here : p = last
    · subst here; simp [stop]
    · have := solid p (Nat.le_refl p) (by omega)
      rw [ite_eq_right this,textIn_until stop n (p+1) (by omega) (by omega) fun i a c => solid i (by omega) c]
      rw [show last-p = (last-(p+1))+1 by omega,List.range_succ_eq_map]
      simp [Function.comp_def,Nat.add_comm,Nat.add_left_comm]

/-- The first zero from `p` ends the text there. -/
theorem text_until {b : ByteArray} {p last : Nat} (stop : byte b last = 0) (le : p ≤ last)
    (solid : ∀ i, p ≤ i → i < last → byte b i ≠ 0) : text b p = (List.range (last-p)).map fun j => byte b (p+j) := by
  by_cases inside : p ≤ b.size
  · refine textIn_until stop _ _ le ?_ solid
    apply Nat.le_of_not_lt
    intro far
    exact solid b.size inside (by omega) (byte_outside (Nat.le_refl _))
  · have : last = p := by
      apply Nat.le_antisymm _ le
      apply Nat.le_of_not_lt
      intro far
      exact solid p (Nat.le_refl p) far (byte_outside (by omega))
    simp [text,show b.size-p = 0 by omega,textIn,this]

theorem stringAt_text {b : ByteArray} {start stop : Nat} {cs : List Nat} (ok : Relr.Elf.Objects.stringAt b start stop = .ok cs) :
    cs = text b start := by
  unfold Relr.Elf.Objects.stringAt at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases h : Relr.Elf.terminator b start (stop-start) with
  | none => rw [h] at ok; cases ok
  | some last =>
    rw [h] at ok
    cases ok
    obtain ⟨le,_,zero,solid⟩ := (Relr.Elf.terminator_iff b start _ last).mp h
    simp only [byte_eq] at zero solid ⊢
    exact (text_until zero le solid).symm

theorem text_small {b : ByteArray} : ∀ (n p : Nat), ∀ c ∈ textIn b n p, c < 256
  | 0, _, c, h => by simp [textIn] at h
  | n+1, p, c, h => by
    unfold textIn at h
    split at h
    · cases h
    · rcases List.mem_cons.mp h with rfl | h
      · exact byte_small _ _
      · exact text_small n (p+1) c h

/-- A name that the Lean linker has read is the text at its place. -/
theorem nameAt_letters {b : ByteArray} {s : Relr.Elf.Objects.Section} {i : Nat} {cs : List Nat}
    (ok : Relr.Elf.Objects.nameAt b s i = .ok cs) : letters (ofLetters cs) = text b (s.start+i) := by
  have := stringAt_text ok
  subst this
  exact CoreLink.letters_exact (text_small _ _)

/-! ## Lists of results -/

theorem mapM_ok {f : α → CoreLink.Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y
  | [], ys, ok => by cases ok; simp
  | x::xs, ys, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨zs,more,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨len,each⟩ := mapM_ok more
    refine ⟨by simp [len],fun i z h => ?_⟩
    cases i with
    | zero => cases h; exact ⟨y,rfl,one⟩
    | succ i => exact each i z (by simpa using h)

theorem array_mapM_ok {f : α → CoreLink.Result β} {xs : Array α} {ys : Array β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases h : xs.toList.mapM f with
  | error => rw [h] at ok; cases ok
  | ok zs =>
    rw [h] at ok
    cases ok
    obtain ⟨len,each⟩ := mapM_ok h
    exact ⟨by simpa using len,fun i x hx => by simpa using each i x (by simpa using hx)⟩

/-! ## The file as the Lean linker reads it -/

theorem x86_format : SystemLink.Machine.format .x86 = {} := rfl

/-- A row of the Lean linker's section table. -/
def row (b : ByteArray) (i : Nat) : Relr.Elf.Objects.Section := Format.readSection {} b i (num b 40 8+i*64)

/-- A symbol of the Lean linker, for the row `i` of the table `st`, with names in `strings`. -/
structure Rows (b : ByteArray) (n : Nat) (st strings : Relr.Elf.Objects.Section) (wide : Option Relr.Elf.Objects.Section)
    (i : Nat) (y : Relr.Elf.Objects.Symbol) : Prop where
  name : Relr.Elf.Objects.nameAt b strings (num b (st.start+24*i) 4) = .ok y.name
  info : y.info = num b (st.start+24*i+4) 1
  value : y.value = num b (st.start+24*i+8) 8
  size : y.size = num b (st.start+24*i+16) 8
  sect : (num b (st.start+24*i+6) 2 = 0xffff ∧ y.sect = (wide.elim 0 fun t => num b (t.start+4*i) 4) ∧ 0xff00 ≤ y.sect ∧ y.sect < n) ∨
    (num b (st.start+24*i+6) 2 < 0xff00 ∧ y.sect = num b (st.start+24*i+6) 2 ∧ y.sect < n) ∨
    (num b (st.start+24*i+6) 2 ∈ [0xfff1,0xfff2,0xff02] ∧ y.sect = 0x100000000+num b (st.start+24*i+6) 2)

/-- What reading the tables of an object establishes. -/
structure Tables (b : ByteArray) (f : FileInfo) : Prop where
  sections : f.sections = (Array.range (readSections b).size).map (row b)
  small : (readSections b).size < 0x100000000
  extents : ∀ s ∈ f.sections, s.index = 0 ∧ s.kind = 0 ∨ s.index ≠ 0 ∧ s.kind ≠ 0 ∧ (s.kind = 8 ∨ s.start+s.size ≤ b.size)
  symbols : (f.symbols = #[] ∧ ∀ s ∈ f.sections, Relr.Elf.Objects.symbolIndependent s = true) ∨
    ∃ st strings, f.sections.filter (·.kind == 2) = #[st] ∧ f.sections[st.link]? = some strings ∧ f.table = st.index ∧
      f.symbols.size = st.size/24 ∧ (f.sections.filter (·.kind == 18)).size ≤ 1 ∧
      ∀ (i : Nat) (y : Relr.Elf.Objects.Symbol), f.symbols[i]? = some y → Rows b (readSections b).size st strings (f.sections.filter (·.kind == 18))[0]? i y

theorem sections_count {b : ByteArray} (some_ : 0 < Format.sectionCount {} b) : Format.sectionCount {} b = (readSections b).size := by
  unfold Format.sectionCount Format.sections at some_ ⊢
  unfold readSections
  simp only [usual_number,usual_address,Array.size_map,Array.size_range,Format.header,Format.tableField] at some_ ⊢
  simp only [show 40+3*8-4 = 60 from rfl,show 24+2*8 = 40 from rfl,show ∀ p : Nat, p+8+3*8 = p+32 from fun p => by omega] at some_ ⊢
  by_cases zero : num b 60 2 = 0
  · by_cases none_ : num b 40 8 = 0
    · simp [zero,none_] at some_
    · simp [zero,none_]
  · simp [zero]

/-- Every reader here has a check of this form. -/
theorem checked {test : Bool} {reason : String} {u : Unit}
    (h : (if test then Except.ok () else Except.error reason : Except String Unit) = .ok u) : test = true := by
  cases test
  · cases h
  · rfl

theorem readSymbol_parts (b : ByteArray) (p : Nat) : Format.readSymbol {} b p =
    (num b p 4,num b (p+4) 1,num b (p+5) 1,num b (p+6) 2,num b (p+8) 8,num b (p+16) 8) := by
  simp only [Format.readSymbol,usual_number]
  rfl

theorem singled (st : Relr.Elf.Objects.Section) (g : Relr.Elf.Objects.Section → Except String FileInfo)
    (e : Array Relr.Elf.Objects.Section → Except String FileInfo) :
    Format.readInfo.match_6 (motive := fun _ => Except String FileInfo) ⟨[st]⟩ g e = g st := rfl

theorem readInfo_tables {b : ByteArray} {f : FileInfo} (ok : Format.readInfo {} 1 62 b = .ok f) : Tables b f := by
  unfold Format.readInfo at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,counted,ok⟩ := bind_ok.mp ok
  have counted := checked counted
  simp only [Bool.and_eq_true,decide_eq_true_eq] at counted
  obtain ⟨⟨⟨some_,small⟩,_⟩,_⟩ := counted
  have count := sections_count some_
  rw [count] at small ok
  rw [ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  have place : ∀ i : Nat, Format.readSection {} b i (Format.sections {} b+i*Format.section_ {}) = row b i := fun i => by
    unfold row Format.sections
    rw [usual_address]
    rfl
  rw [show (fun i : Nat => Format.readSection {} b i (Format.sections {} b+i*Format.section_ {})) = row b from funext place] at ok
  rw [ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at ok
  obtain ⟨_,extents,ok⟩ := bind_ok.mp ok
  have extents := checked extents
  have extents : ∀ s ∈ (Array.range (readSections b).size).map (row b), s.index = 0 ∧ s.kind = 0 ∨
      s.index ≠ 0 ∧ s.kind ≠ 0 ∧ (s.kind = 8 ∨ s.start+s.size ≤ b.size) := fun s hs => by
    have := Array.all_eq_true'.mp extents s hs
    split at this
    · rename_i zero; exact .inl ⟨by simpa using zero,by simpa using this⟩
    · rename_i other
      exact .inr ⟨by simpa using other,by simpa using this⟩
  by_cases free : ((Array.range (readSections b).size).map (row b)).all Relr.Elf.Objects.symbolIndependent = true
  · rw [ite_eq_left free] at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨rfl,small,extents,.inl ⟨rfl,fun s hs => Array.all_eq_true'.mp free s hs⟩⟩
  · rw [ite_eq_right free] at ok
    generalize one : ((Array.range (readSections b).size).map (row b)).filter (·.kind == 2) = a at ok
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
      obtain ⟨_,shape,ok⟩ := bind_ok.mp ok
      obtain ⟨_,wide,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      have shape := checked shape
      have wide := checked wide
      obtain ⟨ys,rows,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨len,each⟩ := array_mapM_ok rows
      refine ⟨rfl,small,extents,.inr ⟨st,strings,one,at_,rfl,by simpa [Format.symbol] using len,by simpa using wide,fun i y hy => ?_⟩⟩
      have lt : i < st.size/24 := by
        have := (Array.getElem?_eq_some_iff.mp hy).1
        simpa [len,Format.symbol] using this
      obtain ⟨z,hz,read⟩ := each i i (by simp [Format.symbol,lt])
      cases hz.symm.trans hy
      rw [readSymbol_parts,show Format.symbol {} = 24 from rfl] at read
      dsimp only at read
      rw [ite_eq_right (show ¬(!(1 : Nat) == 1) = true by decide),ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at read
      -- Every branch ends with the name, after some checks of the section.
      split at read
      · rename_i escape
        obtain ⟨_,large,read⟩ := bind_ok.mp read
        have large := checked large
        obtain ⟨_,same,read⟩ := bind_ok.mp read; cases same
        obtain ⟨name,named,read⟩ := bind_ok.mp read
        cases read
        simp only [Bool.and_eq_true,decide_eq_true_eq] at large
        exact ⟨named,rfl,rfl,rfl,.inl ⟨by simpa using escape,by simp only [usual_number],large.1,large.2⟩⟩
      · obtain ⟨_,_,read⟩ := bind_ok.mp read
        split at read
        · rename_i direct
          obtain ⟨_,inside,read⟩ := bind_ok.mp read
          have inside := checked inside
          obtain ⟨_,same,read⟩ := bind_ok.mp read; cases same
          obtain ⟨name,named,read⟩ := bind_ok.mp read
          cases read
          exact ⟨named,rfl,rfl,rfl,.inr (.inl ⟨direct,rfl,by simpa using inside⟩)⟩
        · obtain ⟨_,special,read⟩ := bind_ok.mp read
          have special := checked special
          obtain ⟨_,same,read⟩ := bind_ok.mp read; cases same
          obtain ⟨name,named,read⟩ := bind_ok.mp read
          cases read
          exact ⟨named,rfl,rfl,rfl,.inr (.inr ⟨by simpa [or_assoc] using special,rfl⟩)⟩

/-! ## Sections and symbols of a decoded object -/

attribute [local irreducible] num byte text signed

theorem names_start (b : ByteArray) : (row b (Format.sectionNames {} b)).start =
    num b (num b 40 8+64*(if num b 62 2 = 0xffff then num b (num b 40 8+40) 4 else num b 62 2)+24) 8 := by
  have index : Format.sectionNames {} b = if num b 62 2 = 0xffff then num b (num b 40 8+40) 4 else num b 62 2 := by
    unfold Format.sectionNames
    rw [usual_number,usual_number,show Format.sections {} b = num b 40 8 from usual_address b 40]
    by_cases h : num b 62 2 = 0xffff
    · rw [ite_eq_left h,ite_eq_left (show (num b (Format.header {}-2) 2 == 0xffff) = true from beq_iff_eq.mpr h)]
      rfl
    · rw [ite_eq_right h,ite_eq_right (show ¬(num b (Format.header {}-2) 2 == 0xffff) = true from fun e => h (beq_iff_eq.mp e))]
      rfl
  rw [index]
  generalize (if num b 62 2 = 0xffff then num b (num b 40 8+40) 4 else num b 62 2) = k
  rw [Nat.mul_comm 64 k]
  exact usual_address b (num b 40 8+k*64+24)

theorem ours_section {b : ByteArray} {i : Nat} (h : i < (readSections b).size) : (readSections b)[i]? = some
    ⟨text b ((row b (Format.sectionNames {} b)).start+num b (num b 40 8+64*i) 4),(row b i).kind,(row b i).flags,(row b i).start,(row b i).size,(row b i).link,
      (row b i).info,num b (num b 40 8+64*i+48) 8,(row b i).stride⟩ := by
  rw [names_start]
  have h' := h
  unfold readSections at h' ⊢
  simp only [Array.size_map,Array.size_range] at h'
  rw [Array.getElem?_map,Array.getElem?_range,ite_eq_left h',Option.map_some]
  congr 1
  unfold readSection
  have fields : ((row b i).kind,(row b i).flags,(row b i).start,(row b i).size,(row b i).link,(row b i).info,(row b i).stride) =
      (num b (num b 40 8+64*i+4) 4,num b (num b 40 8+64*i+8) 8,num b (num b 40 8+64*i+24) 8,num b (num b 40 8+64*i+32) 8,
        num b (num b 40 8+64*i+40) 4,num b (num b 40 8+64*i+44) 4,num b (num b 40 8+64*i+56) 8) := by
    unfold row Format.readSection
    simp only [usual_number,usual_address,Nat.mul_comm i 64]
  simp only [Prod.mk.injEq] at fields
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := fields
  rw [a1,a2,a3,a4,a5,a6,a7]

/-- A section of the Lean linker and one of the short description are the same. Memory comes only to loaded ones. -/
structure SameSection (b : ByteArray) (i : Nat) (s : Section) (c : SystemLink.Contribution) : Prop where
  index : c.index = i
  name : letters c.name = s.name
  kind : c.kind = s.kind
  size : c.size = s.size
  link : c.link = s.link
  entry : c.stride = s.entry
  align : c.align = max 1 s.align
  loaded : c.alloc = s.loaded
  flags : s.loaded = true → c.flags = s.flags
  data : s.loaded = true → s.kind ≠ 8 → c.data = b.extract s.offset (s.offset+s.size) ∧
    (s.kind ≠ 0 → s.offset+s.size ≤ b.size)

theorem machine_read (b : ByteArray) (p n : Nat) : SystemLink.Machine.read .x86 b p n = num b p n := by
  unfold SystemLink.Machine.read
  rw [x86_format,usual_number]

theorem head_place (b : ByteArray) (i : Nat) : SystemLink.Machine.x86.format.sections b+
    SystemLink.Machine.x86.format.section_*(row b i).index = num b 40 8+64*i := by
  rw [x86_format,show Format.sections {} b = num b 40 8 from usual_address b 40]
  rfl

theorem section_same {b : ByteArray} {f : FileInfo} (t : Tables b f) {tables : Std.HashMap Nat (Array Relr.Elf.Objects.Section)}
    {names : Relr.Elf.Objects.Section} (named : f.sections[Format.sectionNames {} b]? = some names) {i : Nat} (lt : i < (readSections b).size)
    {c : SystemLink.Contribution} (ok : SystemLink.readSection .x86 b f tables names (row b i) = .ok c) :
    ∃ s, (readSections b)[i]? = some s ∧ SameSection b i s c := by
  refine ⟨_,ours_section lt,?_⟩
  have names_ : names = row b (Format.sectionNames {} b) := by
    rw [t.sections] at named
    simp only [Array.getElem?_map,Option.map_eq_some_iff] at named
    obtain ⟨j,at_,rfl⟩ := named
    obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    simp
  have extent := t.extents (row b i) (by rw [t.sections]; exact Array.mem_map_of_mem (Array.mem_range.mpr lt))
  unfold SystemLink.readSection at ok
  dsimp only at ok
  rw [head_place] at ok
  obtain ⟨name,read,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  have name_ : letters (ofLetters name) = text b ((row b (Format.sectionNames {} b)).start+num b (num b 40 8+64*i) 4) := by
    rw [names_] at read
    rw [nameAt_letters read,machine_read]
  have align_ : SystemLink.Machine.x86.format.sectionAlign b (num b 40 8+64*i) = num b (num b 40 8+64*i+48) 8 := usual_address b _
  rw [align_] at ok
  have index_ : (row b i).index = i := rfl
  by_cases live : ((row b i).flags &&& 2 != 0 && (row b i).flags &&& 0x80000000 == 0) = true
  · rw [ite_eq_left live,ite_eq_left (show ((row b i).flags &&& 2 != 0 && (row b i).flags &&& 0x80000000 == 0 || (row b i).kind == 7) = true by rw [live]; rfl)] at ok
    obtain ⟨relocs,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    replace ok := Except.ok.inj ok
    subst ok
    have live' := live
    simp only [Bool.and_eq_true] at live'
    refine ⟨index_,name_,rfl,rfl,rfl,rfl,rfl,?_,fun _ => ?_,fun _ stored => ⟨?_,fun some_ => ?_⟩⟩
    · dsimp only [SystemLink.Contribution.alloc,Section.loaded]
      rw [live,live'.1]
    · rfl
    · dsimp only at stored ⊢
      rw [live,ite_eq_left (by simpa using stored)]
    · rcases extent with ⟨_,none_⟩ | ⟨_,_,none_ | fits⟩
      · exact absurd none_ some_
      · exact absurd none_ stored
      · exact fits
  · rw [ite_eq_right live] at ok
    -- A note can have relocations, too.
    split at ok <;>
    · obtain ⟨relocs,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      replace ok := Except.ok.inj ok
      subst ok
      have dead : (⟨text b ((row b (Format.sectionNames {} b)).start+num b (num b 40 8+64*i) 4),(row b i).kind,(row b i).flags,(row b i).start,(row b i).size,(row b i).link,
        (row b i).info,num b (num b 40 8+64*i+48) 8,(row b i).stride⟩ : Section).loaded = false := by simpa [Section.loaded] using live
      refine ⟨index_,name_,rfl,rfl,rfl,rfl,rfl,?_,fun h => ?_,fun h => ?_⟩
      · rw [dead]
        dsimp only [SystemLink.Contribution.alloc]
        rw [Nat.and_xor_distrib_right,Nat.and_assoc]
        simp
      · rw [dead] at h; cases h
      · rw [dead] at h; cases h

/-- The symbol table that the short description finds is the one of the Lean linker. -/
theorem ours_tables {b : ByteArray} {f : FileInfo} (t : Tables b f) (kind : Nat) :
    ((readSections b).toList.find? (·.kind == kind)).map (fun s => (s.offset,s.size,s.link)) =
      (f.sections.filter (·.kind == kind))[0]?.map (fun s => (s.start,s.size,s.link)) := by
  have each : (readSections b).toList.map (fun s => (s.kind,s.offset,s.size,s.link)) =
      f.sections.toList.map (fun s => (s.kind,s.start,s.size,s.link)) := by
    apply List.ext_getElem?
    intro i
    rw [t.sections]
    simp only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_map]
    by_cases lt : i < (readSections b).size
    · rw [ours_section lt,Array.getElem?_range,ite_eq_left lt]
      rfl
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp; omega)]
      rfl
  have found : ∀ {α : Type} (xs : List α) (k : α → Nat × Nat × Nat × Nat),
      ((xs.map k).find? (·.1 == kind)).map (·.2) = (xs.find? fun x => (k x).1 == kind).map fun x => (k x).2 := fun xs k => by
    rw [List.find?_map]
    simp [Function.comp_def]
  have a := found (readSections b).toList (fun s => (s.kind,s.offset,s.size,s.link))
  have c := found f.sections.toList (fun s => (s.kind,s.start,s.size,s.link))
  rw [each] at a
  rw [← a,c,← Array.getElem?_toList,Array.toList_filter,← List.head?_eq_getElem?,List.head?_filter]

/-- A symbol as the Lean linker reads it from the table, and the same of the short description. -/
structure SameRow (s : Symbol) (y : Relr.Elf.Objects.Symbol) : Prop where
  name : s.name = y.name
  bind : s.bind = y.binding
  kind : s.kind = y.kind
  value : s.value = y.value
  size : s.size = y.size
  same : s.same = none
  place : (s.common = false ∧ s.absolute = false ∧ s.place = y.sect ∧ y.sect < 0x100000000) ∨
    (s.absolute = true ∧ y.sect = 0x10000fff1) ∨ (s.common = true ∧ s.absolute = false ∧ (y.sect = 0x10000fff2 ∨ y.sect = 0x10000ff02))
  /-- Only a direct section number can be zero. -/
  solid : s.place = 0 ↔ y.sect = 0

theorem byte_num (b : ByteArray) (p : Nat) : num b p 1 = byte b p := by
  unfold num
  simp [List.range,List.range.loop]

theorem ours_symbols {b : ByteArray} {f : FileInfo} (t : Tables b f) : (readSymbols b (readSections b)).size = f.symbols.size ∧
    ∀ (i : Nat) (y : Relr.Elf.Objects.Symbol), f.symbols[i]? = some y → ∃ s, (readSymbols b (readSections b))[i]? = some s ∧ SameRow s y := by
  have table := ours_tables t 2
  have wide := ours_tables t 18
  rcases t.symbols with ⟨none_,free⟩ | ⟨st,strings,one,at_,_,size,_,rows⟩
  · have empty : f.sections.filter (·.kind == 2) = #[] := by
      rw [Array.filter_eq_empty_iff]
      intro s hs two
      have := free s hs
      simp [Relr.Elf.Objects.symbolIndependent,eq_of_beq two] at this
    rw [empty] at table
    have lost : (readSections b).toList.find? (·.kind == 2) = none := by simpa using table
    unfold readSymbols
    rw [lost,none_]
    simp
  · rw [one] at table
    simp only [List.size_toArray,List.length_cons,List.length_nil,Nat.zero_add,Nat.lt_add_one,getElem?_pos,List.getElem_toArray,
      List.getElem_cons_zero,Option.map_some,Option.map_eq_some_iff,Prod.mk.injEq] at table
    obtain ⟨own,found,start,own_size,link⟩ := table
    have names : (readSections b)[own.link]!.offset = strings.start := by
      rw [t.sections] at at_
      simp only [Array.getElem?_map,Option.map_eq_some_iff] at at_
      obtain ⟨j,hj,rfl⟩ := at_
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hj
      simp only [Array.size_range] at lt
      rw [link,getElem!_def,ours_section lt]
      simp
    have large : (((readSections b).toList.find? (·.kind == 18)).map (·.offset)) = ((f.sections.filter (·.kind == 18))[0]?).map (·.start) := by
      have := congrArg (Option.map (·.1)) wide
      simpa [Function.comp_def] using this
    unfold readSymbols
    rw [found]
    dsimp only
    rw [names,large,own_size]
    refine ⟨by simp [size],fun i y hy => ?_⟩
    have lt : i < st.size/24 := size ▸ (Array.getElem?_eq_some_iff.mp hy).1
    have r := rows i y hy
    refine ⟨_,by rw [Array.getElem?_map,Array.getElem?_range,ite_eq_left lt]; rfl,?_⟩
    rw [start]
    have small := t.small
    have info : byte b (st.start+24*i+4) = y.info := by rw [r.info,byte_num]
    have name : text b (strings.start+num b (st.start+24*i) 4) = y.name := (stringAt_text r.name).symm
    have shape : ∀ {place : Nat} {extended : Bool}, (let s : Symbol := ⟨y.name,y.info/16,y.info%16,place,extended,y.value,y.size,none⟩
        ((s.common = false ∧ s.absolute = false ∧ s.place = y.sect ∧ y.sect < 0x100000000) ∨
          (s.absolute = true ∧ y.sect = 0x10000fff1) ∨ (s.common = true ∧ s.absolute = false ∧ (y.sect = 0x10000fff2 ∨ y.sect = 0x10000ff02))) ∧
        (s.place = 0 ↔ y.sect = 0)) → SameRow ⟨y.name,y.info/16,y.info%16,place,extended,y.value,y.size,none⟩ y :=
      fun h => ⟨rfl,rfl,rfl,rfl,rfl,rfl,h.1,h.2⟩
    dsimp only
    rw [info,name,← r.value,← r.size]
    apply shape
    dsimp only [Symbol.common,Symbol.absolute]
    generalize hv : num b (st.start+24*i+6) 2 = v at *
    have sect := r.sect
    rw [hv] at sect
    rcases sect with ⟨rfl,eq,big,inside⟩ | ⟨direct,eq,inside⟩ | ⟨special,eq⟩
    · cases w : (f.sections.filter (·.kind == 18))[0]? with
      | none => rw [w] at eq; simp only [Option.elim_none] at eq; omega
      | some u =>
        rw [w] at eq
        simp only [Option.elim_some] at eq
        simp only [BEq.rfl,ite_true,Bool.not_true,Bool.false_and,Option.map_some,Option.getD_some,← eq]
        exact ⟨.inl ⟨by simp,by simp,by simp,by omega⟩,by simp⟩
    · have no : (v == 0xffff) = false := by simp; omega
      simp only [no,Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
      refine ⟨.inl ⟨by simp; omega,by simp; omega,eq.symm,by omega⟩,by rw [eq]⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at special
      -- Reduce the extended-index branch once, before substituting the reserved numbers.
      have no : (v == 0xffff) = false := by rcases special with rfl | rfl | rfl <;> decide
      simp only [no,Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
      rcases special with rfl | rfl | rfl
      · exact ⟨.inr (.inl ⟨rfl,eq⟩),by simp [eq]⟩
      · exact ⟨.inr (.inr ⟨rfl,rfl,.inl eq⟩),by simp [eq]⟩
      · exact ⟨.inr (.inr ⟨rfl,rfl,.inr eq⟩),by simp [eq]⟩

end Short
