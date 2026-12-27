import LinkReferenceStrings
import LinkReferenceInput

/-! The input directory and symbol slots of a successful ELF64 read.
Rows are indexed, so a repeated entry cannot stand in for a missing one. -/
namespace LinkObjects
open Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem read_slots {α β : Type} {xs : List α} {f : α → ResultOf β} {ys : List β}
    (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp [pure,Except.pure] at ok; simp [ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,rest⟩ := bind_read ok
    obtain ⟨zs,tail,h⟩ := bind_read rest
    change Except.ok (ε := String) (y :: zs) = _ at h
    cases h
    obtain ⟨len,slot⟩ := ih tail
    refine ⟨by simp [len],?_⟩
    rintro (_|i) a pos
    · simp at pos
      subst a
      exact ⟨y,rfl,hy⟩
    · exact slot i a pos

def SectionRow (b : ByteArray) (i : Nat) (s : Section) : Prop :=
  let p := number b 40 8 + i*64
  p+64 ≤ b.size ∧ s.index = i ∧ s.kind = number b (p+4) 4 ∧
    s.flags = number b (p+8) 8 ∧ s.start = number b (p+24) 8 ∧
    s.size = number b (p+32) 8 ∧ s.link = number b (p+40) 4 ∧
    s.info = number b (p+44) 4 ∧ s.stride = number b (p+56) 8

private def directory (b : ByteArray) :=
  (List.range (sectionCount b)).toArray.map fun i =>
    let p := number b 40 8 + i*64
    Section.mk i (number b (p+4) 4) (number b (p+8) 8) (number b (p+24) 8)
      (number b (p+32) 8) (number b (p+40) 4) (number b (p+44) 4) (number b (p+56) 8)

/-- The two-byte st_shndx of an input symbol and, for an escape,
the exact word from the linked SHT_SYMTAB_SHNDX at the same ordinal. -/
def SymbolIndex (b : ByteArray) (st : Section) (i raw resolved : Nat) : Prop :=
  if indexedFile (number b 16 2) then
    ∃ extra, indexTable b (directory b) st = .ok extra ∧ resolveIndex b extra i raw = .ok resolved
  else resolved = raw

def SymbolRow (b : ByteArray) (st strings : Section) (i : Nat) (sym : Symbol) : Prop :=
  let p := st.start + i*24
  p+24 ≤ st.start+st.size ∧
    StringBytes b (strings.start + number b p 4) (strings.start + strings.size) sym.name ∧
    SymbolIndex b st i (number b (p+6) 2) sym.sect ∧ sym.info = number b (p+4) 1 ∧ sym.other = number b (p+5) 1 ∧
    sym.value = number b (p+8) 8 ∧ sym.size = number b (p+16) 8

/-- With no table the directory uses SHN_UNDEF and there are no
symbol rows. The null section can still encode the directory size. -/
def TableFormat (f : FileInfo) (st strings : Section) : Prop :=
  (st.kind = 2 ∧ st.stride = 24 ∧ strings.kind = 3) ∨
    (f.table = 0 ∧ f.symbols.size = 0 ∧ f.sections.toList.all symbolIndependent ∧ st.info = 0)

def Tables (b : ByteArray) (f : FileInfo) : Prop :=
  f.sections.size = sectionCount b ∧ f.sections.size < 0x100000000 ∧
  (∀ i s, f.sections[i]? = some s → SectionRow b i s) ∧
  ∃ st strings, f.sections[f.table]? = some st ∧ st.index = f.table ∧ TableFormat f st strings ∧
    st.start+st.size ≤ b.size ∧ f.sections[st.link]? = some strings ∧
    strings.index = st.link ∧ strings.start+strings.size ≤ b.size ∧
    f.symbols.size*24 = (if st.kind = 2 then st.size else 0) ∧
    ∀ i sym, f.symbols[i]? = some sym → SymbolRow b st strings i sym

/-- Use the section rows decoded from this file to recover the physical
index associated with a raw symbol from a second ELF reader. -/
theorem Tables.index {b : ByteArray} {f : FileInfo} {st i raw resolved}
    (t : Tables b f) (ok : SymbolIndex b st i raw resolved) :
    if indexedFile (number b 16 2) then
      ∃ extra, indexTable b f.sections st = .ok extra ∧ resolveIndex b extra i raw = .ok resolved
    else resolved = raw := by
  have same : f.sections = directory b := by
    apply Array.ext
    · simpa [directory] using t.1
    intro n left right
    have row := t.2.2.1 n f.sections[n] (Array.getElem?_eq_getElem left)
    obtain ⟨_,index,kind,flags,start,size,link,info,stride⟩ := row
    simp only [directory,Array.getElem_map,List.getElem_toArray,List.getElem_range]
    generalize h : f.sections[n] = s at index kind flags start size link info stride ⊢
    rw [← kind,← flags,← start,← size,← link,← info,← stride,← index]
  rw [same]
  exact ok

private theorem symbol_rows {b : ByteArray} {st strings : Section} {syms : List Symbol}
    (read : (if indexedFile (number b 16 2) then indexedSymbols b (directory b) st strings
      else (List.range (st.size/24)).mapM (readSymbol b 8 st strings)) = .ok syms) :
    syms.length = st.size/24 ∧ ∀ i sym, syms[i]? = some sym → SymbolRow b st strings i sym := by
  split at read
  · rename_i kind
    obtain ⟨extra,index,read⟩ := bind_read read
    obtain ⟨size,slots⟩ := read_slots read
    rw [List.length_range] at size
    refine ⟨size,?_⟩
    intro i sym row
    have lt := (List.getElem?_eq_some_iff.mp row).choose
    rw [size] at lt
    obtain ⟨s,pos,decoded⟩ := slots i i (List.getElem?_range lt)
    rw [row,Option.some.injEq] at pos
    subst s
    obtain ⟨raw,first,more⟩ := bind_read decoded
    obtain ⟨name,bytes,e⟩ := bind_read first
    obtain ⟨sec,word,h⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at e h
    subst raw sym
    refine ⟨by omega,string_iff.mp bytes,?_,rfl,rfl,rfl,rfl⟩
    simp only [SymbolIndex,kind,ite_true]
    exact ⟨extra,index,word⟩
  · rename_i kind
    obtain ⟨size,slots⟩ := read_slots read
    rw [List.length_range] at size
    refine ⟨size,?_⟩
    intro i sym row
    have lt := (List.getElem?_eq_some_iff.mp row).choose
    rw [size] at lt
    obtain ⟨s,pos,decoded⟩ := slots i i (List.getElem?_range lt)
    rw [row,Option.some.injEq] at pos
    subst s
    obtain ⟨name,bytes,e⟩ := bind_read decoded
    simp only [pure,Except.pure,Except.ok.injEq] at e
    subst sym
    refine ⟨by omega,string_iff.mp bytes,?_,rfl,rfl,rfl,rfl⟩
    rw [SymbolIndex,ite_eq_right kind]
    rfl

private theorem section_rows {b : ByteArray}
    (fits : number b 40 8 + 64 * sectionCount b ≤ b.size)
    (i : Nat) (s : Section) (atRow : (directory b)[i]? = some s) : SectionRow b i s := by
  obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp atRow
  simp [directory] at hi
  rw [directory,Array.getElem?_map,List.getElem?_toArray,List.getElem?_range hi,
    Option.map_some,Option.some.injEq] at atRow
  subst s
  exact ⟨by omega,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem no_symbols {b : ByteArray} (nonempty : 0 < sectionCount b ∧ sectionCount b < 0x100000000)
    (fits : number b 40 8 + 64 * sectionCount b ≤ b.size)
    (free : (directory b).toList.all symbolIndependent)
    (empty : ((number b (number b 40 8+24) 8 = 0 ∧ number b (number b 40 8+32) 8 ≤ b.size) ∧
      number b (number b 40 8+44) 4 = 0) ∧
      ∃ t, (directory b)[number b (number b 40 8+40) 4]? = some t ∧ t.start+t.size ≤ b.size) :
    Tables b ⟨directory b,0,#[]⟩ := by
  have rows := section_rows fits
  have pos : 0 < (directory b).size := by simpa [directory] using nonempty.1
  let s := (directory b)[0]
  have get : (directory b)[0]? = some s := Array.getElem?_eq_getElem pos
  obtain ⟨_,idx,_,_,start,size,link,info,_⟩ := rows _ _ get
  have ok := List.all_eq_true.mp free s (List.mem_iff_getElem?.mpr ⟨0,by simpa using get⟩)
  have kind : s.kind ≠ 2 := by simp [symbolIndependent] at ok; grind
  obtain ⟨⟨⟨zero,length⟩,info0⟩,t,names,extent⟩ := empty
  have bound : s.start+s.size ≤ b.size := by simpa [start,size,zero] using length
  have first : s.info = 0 := by simp [info,info0]
  refine ⟨by simp [directory],?_,rows,s,t,get,idx,.inr ⟨rfl,rfl,free,first⟩,bound,?_,
    ?_,extent,?_,?_⟩
  · simp [directory]
    omega
  · simpa [link] using names
  · simpa [link] using (rows _ _ names).2.1
  · simp [kind]
  · simp

theorem tables {b f kind} (ok : readInfoAs 8 kind b = .ok f) : Tables b f := by
  obtain ⟨_,header,more⟩ := bind_read ok
  have fileKind : number b 16 2 = kind := by
    have hdr := checked header
    simp only [Bool.and_eq_true,beq_iff_eq] at hdr
    exact hdr.1.1.1.1.2
  obtain ⟨_,limits,more⟩ := bind_read more
  simp only [show (8 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at more
  have lim := checked limits
  simp at lim
  replace lim := lim.1
  have rows := section_rows (b := b) lim.2
  split at more
  case' isTrue => obtain ⟨_,_,more⟩ := bind_read more
  all_goals
    split at more
    case' isTrue =>
      rename_i condition
      obtain ⟨_,null,eq⟩ := bind_read more
      simp only [pure,Except.pure,Except.ok.injEq] at eq
      subst f
      have empty := checked null
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.any_eq_true] at empty
      exact no_symbols lim.1.1 lim.2 ((Bool.and_eq_true ..).mp condition).2 empty
    split at more
    case h_2 => cases more
    rename_i st header
    split at more
    case h_2 => cases more
    rename_i strings found
    obtain ⟨_,checkedTables,more⟩ := bind_read more
    obtain ⟨syms,read,h⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst f
    have check := checked checkedTables
    simp at check
    change (directory b).toList.filter (fun s => s.kind == 2) = [st] at header
    have m := List.mem_filter.mp (show st ∈ (directory b).toList.filter (fun s => s.kind == 2) by
      rw [header]; exact .head _)
    obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp m.1
    rw [Array.getElem?_toList] at slot
    have idx := (rows j st slot).2.1
    have read' : (if indexedFile (number b 16 2) then indexedSymbols b (directory b) st strings
        else (List.range (st.size/24)).mapM (readSymbol b 8 st strings)) = .ok syms := by
      rw [fileKind]
      simp only [show (8 == 8) = true by rfl,
        show (2 == 2) = true by rfl,Bool.true_and,Bool.and_true] at read
      exact read
    obtain ⟨len,items⟩ := symbol_rows read'
    change Tables b ⟨directory b,st.index,syms.toArray⟩
    refine ⟨by simp [directory],by simp [directory]; omega,rows,st,strings,?_,rfl,
      .inl ⟨beq_iff_eq.mp m.2,check.1.1.1.1,check.1.2⟩,
      check.1.1.2,found,(rows st.link strings found).2.1,check.2,?_,?_⟩
    · change (directory b)[st.index]? = some st
      rwa [idx]
    · simp only [List.size_toArray,len,beq_iff_eq.mp m.2,ite_true]
      omega
    · intro i sym atRow
      change syms.toArray[i]? = some sym at atRow
      rw [List.getElem?_toArray] at atRow
      exact items i sym atRow

theorem Tables.symbol {b f} (rows : Tables b f) {i : Nat} {sym : Symbol}
    (atRow : f.symbols[i]? = some sym) :
    ∃ st strings, f.sections[f.table]? = some st ∧ st.kind = 2 ∧ st.start+st.size ≤ b.size ∧
      f.sections[st.link]? = some strings ∧ strings.kind = 3 ∧
      SymbolRow b st strings i sym ∧ ∀ c ∈ sym.name, c < 256 := by
  obtain ⟨_,_,_,st,strings,get,_,format,extent,lookup,_,_,_,read⟩ := rows
  rcases format with ⟨kind,_,str⟩ | ⟨_,empty,_⟩
  case inr =>
    have := (Array.getElem?_eq_some_iff.mp atRow).choose
    omega
  have row := read i sym atRow
  exact ⟨st,strings,get,kind,extent,lookup,str,row,row.2.1.small⟩

theorem same_name {b f c g} (left : readInfoAs 8 1 b = .ok f)
    (right : readInfoAs 8 1 c = .ok g) {i j : Nat} {x y : Symbol}
    (a : f.symbols[i]? = some x) (d : g.symbols[j]? = some y) :
    key x.name = key y.name ↔ x.name = y.name := by
  obtain ⟨_,_,_,_,_,_,_,_,hx⟩ := (tables left).symbol a
  obtain ⟨_,_,_,_,_,_,_,_,hy⟩ := (tables right).symbol d
  exact ⟨key_unique hx hy,congrArg key⟩

end LinkObjects

namespace LinkReference
open LinkObjects Relr.Elf.Objects

theorem input_tables {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ members, r.members = .ok members ∧
      ∀ b ∈ r.regular ++ members, ∃ f, readInfoAs 8 1 b = .ok f ∧ Tables b f := by
  obtain ⟨members,read,_,all,_⟩ := prepared ok
  refine ⟨members,read,?_⟩
  intro b m
  obtain ⟨idx,member⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨f,file,_⟩ := all idx b member
  exact ⟨f,file,tables file⟩

end LinkReference
