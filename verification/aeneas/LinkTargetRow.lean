import LinkTargetInput
import LinkReferenceExtended

/-! For each accepted ELF symbol table slot the generated Rust readers
return the raw ELF fields and the same byte string. Resolve the optional
index word at the same ordinal before constructing a declaration. -/
open Aeneas Aeneas.Std Result
open Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects LinkObjects
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def readInput (data strings : Bytes) (pos : Std.Usize) : Result (Option (Sym × Bytes)) := do
  let decoded ← bald_elf_replace_elf.Symbol.impl.read data pos
  match decoded with
  | none => ok none
  | some s =>
    let key ← bald_elf_replace_elf.string strings s.name
    ok (key.map fun x => (importSymbol s,x))

def Reads (b : ByteArray) (f : FileInfo) (i : Nat) (s : Sym) (key : Bytes) : Prop :=
  ∃ (st strings : Section), f.sections[f.table]? = some st ∧ f.sections[st.link]? = some strings ∧
    ∃ (h : st.size ≤ Std.Usize.max) (g : strings.size ≤ Std.Usize.max) (pos : Std.Usize),
      pos.val = i*24 ∧ readInput (table b st h) (table b strings g) pos = ok (some (s,key))

structure SameSymbol (s : Sym) (key : Bytes) (row : Objects.Symbol) : Prop where
  spelling : key.val.map UScalar.val = row.name
  info : s.info.val = row.info
  other : s.other.val = row.other
  sect : IndexField row.sect s.shndx.val
  value : s.value.val = row.value
  size : s.size.val = row.size

def sectionIndex (b : ByteArray) (f : FileInfo) (i raw : Nat) : Except String Nat := do
  if indexedFile (number b 16 2) b then
    let some st := f.sections[f.table]? | throw "missing symbol table"
    let extra ← indexTable b f.sections st
    return ← resolveIndex b extra i raw
  return raw

theorem read_indexed_row {b : ByteArray} {f : FileInfo} {i : Nat} {sym : Objects.Symbol} (size : b.size ≤ Std.Usize.max)
    (tables : Tables b f) (atRow : f.symbols[i]? = some sym) :
    ∃ s key, Reads b f i s key ∧ SameSymbol s key sym ∧
      sectionIndex b f i s.shndx.val = .ok sym.sect := by
  obtain ⟨st,strings,get,_,extent,lookup,_,row,_⟩ := tables.symbol atRow
  obtain ⟨limit,spell,sect,info,other,value,length⟩ := row
  have ends := spell.1
  have h : st.size ≤ Std.Usize.max := by omega
  have g : strings.size ≤ Std.Usize.max := by omega
  let pos := Std.Usize.ofNatCore (i*24) (by scalar_tac)
  have idx : pos.val = i*24 := by simp [pos]
  obtain ⟨x,read,fields⟩ := symbol_read (table b st h) pos (by rw [idx,table_length]; omega)
  rw [idx] at fields
  obtain ⟨nm,v4,v5,v6,v8,v16⟩ := fields
  rw [table_word (by omega)] at nm v4 v5 v6 v8 v16
  change x.name.val = _ at nm
  rw [← nm] at spell
  obtain ⟨key,string,spelling⟩ := string_read (h := g) x.name spell
  have slot : SymbolIndex b st i (importSymbol x).shndx.val sym.sect := by
    simpa only [v6,Nat.add_assoc] using sect
  have width : (importSymbol x).shndx.val < 2^32 := by scalar_tac
  have count : sectionCount b < 2^32 := tables.1 ▸ tables.2.1
  refine ⟨importSymbol x,key,⟨st,strings,get,lookup,h,g,pos,idx,?_⟩,
    ⟨spelling,?_,?_,slot.field width count,?_,?_⟩,?_⟩
  · simp [readInput,read,string]
  · simp [info,v4,Nat.add_assoc]
  · simp [other,v5,Nat.add_assoc]
  · simp [value,v8,Nat.add_assoc]
  · simp [length,v16,Nat.add_assoc]
  · replace slot := tables.index slot
    unfold sectionIndex
    split at slot
    · rename_i indexed
      obtain ⟨extra,table,decoded⟩ := slot
      simp [indexed,get,table,decoded,Bind.bind,Except.bind]
    · rename_i plain
      simp [plain,slot,pure,Except.pure]

theorem read_row {b : ByteArray} {f : FileInfo} {i : Nat} {sym : Objects.Symbol} (size : b.size ≤ Std.Usize.max)
    (tables : Tables b f) (atRow : f.symbols[i]? = some sym) :
    ∃ s key, Reads b f i s key ∧ SameSymbol s key sym := by
  obtain ⟨s,key,read,same,_⟩ := read_indexed_row size tables atRow
  exact ⟨s,key,read,same⟩

theorem SameSymbol.undefined {s key row} (h : SameSymbol s key row) :
    (s.shndx.val == 0) = (row.sect == 0) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using h.sect.zero

theorem SameSymbol.header {s key row} (h : SameSymbol s key row) :
    (bindOf s).val = row.binding ∧ (tag s).val = row.kind ∧ (vis s).val = row.other % 4 := by
  obtain ⟨b,k,v⟩ := Binding.header s
  simp [b,k,v,h.info,h.other,Objects.Symbol.binding,Objects.Symbol.kind]

end LinkReference.Binding
