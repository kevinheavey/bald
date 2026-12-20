import LinkTargetInput

/-! For each accepted ELF symbol table slot the generated Rust readers
return the same symbol and the same byte string. The string can be
empty and need not be UTF-8. -/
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
  sect : s.shndx.val = row.sect
  value : s.value.val = row.value
  size : s.size.val = row.size

theorem read_row {b : ByteArray} {f : FileInfo} {i : Nat} {sym : Objects.Symbol} (size : b.size ≤ Std.Usize.max)
    (tables : Tables b f) (atRow : f.symbols[i]? = some sym) :
    ∃ s key, Reads b f i s key ∧ SameSymbol s key sym := by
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
  refine ⟨importSymbol x,key,⟨st,strings,get,lookup,h,g,pos,idx,?_⟩,
    ⟨spelling,?_,?_,?_,?_,?_⟩⟩
  · simp [readInput,read,string]
  all_goals simp [info,other,sect,value,length,v4,v5,v6,v8,v16,Nat.add_assoc]

theorem SameSymbol.header {s key row} (h : SameSymbol s key row) :
    (bindOf s).val = row.binding ∧ (tag s).val = row.kind ∧ (vis s).val = row.other % 4 := by
  obtain ⟨b,k,v⟩ := Binding.header s
  simp [b,k,v,h.info,h.other,Objects.Symbol.binding,Objects.Symbol.kind]

end LinkReference.Binding
