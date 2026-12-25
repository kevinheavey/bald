import ExportTable

/-! Where each symbol is after `order`: its row, with its own name and version number, and its position among the ordinary symbols, by
which the writer of the rows asks for it. Each other name of a copied variable has a row of its own. No row is left over. -/
open Aeneas Aeneas.Std
open bald_layout_dyn_gnu_order
open bald_layout_types (CopyAlias DynStringOffset)
open bald_input_types (GlobalId)
open ExportRows
open ExportTable (Ordered before)
namespace SeatedSymbols

/-- The symbols and the other names of copied variables. -/
abbrev count (t : DynsymTables) : Nat := t.dynsyms.val.length + t.aliases.val.length

/-- Symbol `g` with its name at `place` and version number `version` is in row `n`. The rows without an alias have the symbols in order, so
the writer finds it at position `n-1` less the aliases before. -/
structure Seated (t : DynsymTables) (n : Nat) (g : GlobalId) (place : DynStringOffset) (version : Option Std.U16) : Prop where
  row : 0 < n ∧ n ≤ count t
  own : ∀ a ∈ t.aliases.val, symbol a.index ≠ n
  symbol_ : t.dynsyms.val[n-1-before t.aliases.val n]? = some g
  name_ : t.name_offsets.val[n-1-before t.aliases.val n]? = some place
  version_ : t.versym.val[n]? = version
  /-- Relocations find the row in the map. -/
  found : ∃ s, rowAt t.map g = some s ∧ symbol s = n

variable {old new : DynsymTables} {sysv : Bool} {first : Nat} {e : Nat → Nat}

/-- The table is a rearrangement, so everything in the old one has a row. -/
theorem reached (h : Ordered old new sysv first e) {k : Nat} (lt : k < count old) : ∃ q < count old, e q = k := by
  obtain ⟨q,mem,is⟩ := List.mem_map.1 (h.perm.symm.subset (List.mem_range.2 lt))
  exact ⟨q,List.mem_range.1 mem,is⟩

theorem as_many (h : Ordered old new sysv first e) : count new = count old := by unfold count; rw [h.symbols,h.copies]

/-- The symbol in a row that came from a symbol of the old table. -/
theorem seat_of (h : Ordered old new sysv first e) {q : Nat} (lt : q < count old) {g : GlobalId} {place : DynStringOffset}
    (is : old.dynsyms.val[e q]? = some g) (named : old.name_offsets.val[e q]? = some place) :
    Seated new (q+1) g place old.versym.val[e q + 1]? := by
  have low := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨free,symbol_,name_⟩ := h.global q lt low
  have : q+1-1-before new.aliases.val (q+1) = q - before new.aliases.val (q+1) := by omega
  exact ⟨⟨by omega,by rw [as_many h]; omega⟩,free,by rw [this,symbol_,is],by rw [this,name_,named],h.version q lt,h.row q g lt low is⟩

/-- Every symbol has a row, and it keeps its name and its version number. -/
theorem seated (h : Ordered old new sysv first e) {k : Nat} {g : GlobalId} {place : DynStringOffset} (is : old.dynsyms.val[k]? = some g)
    (named : old.name_offsets.val[k]? = some place) : ∃ n, Seated new n g place old.versym.val[k+1]? := by
  have lt := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨q,q_,rfl⟩ := reached h (k := k) (by unfold count; omega)
  exact ⟨q+1,seat_of h q_ is named⟩

/-- Every other name of a copied variable has a row of its own, and it keeps its version number. -/
theorem copy_seated (h : Ordered old new sysv first e) {k : Nat} {a : CopyAlias} (is : old.aliases.val[k]? = some a) :
    ∃ s, { a with index := s } ∈ new.aliases.val ∧ 0 < symbol s ∧ symbol s ≤ count new ∧
      new.versym.val[symbol s]? = old.versym.val[old.dynsyms.val.length+k+1]? := by
  have lt := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨q,q_,at_⟩ := reached h (k := old.dynsyms.val.length+k) (by unfold count; omega)
  obtain ⟨b,s,was,s_,mem⟩ := h.copy q q_ (by omega)
  rw [at_,Nat.add_sub_cancel_left,is] at was
  cases was
  exact ⟨s,mem,by omega,by rw [as_many h]; omega,by rw [s_,h.version q q_,at_]⟩

/-- Every row after the empty one has a symbol of the old table or another name of a copied variable. -/
theorem all_from (h : Ordered old new sysv first e) (offsets : old.name_offsets.val.length = old.dynsyms.val.length) {n : Nat} (n_ : 0 < n)
    (le : n ≤ count new) :
    (∃ (k : Nat) (g : GlobalId) (place : DynStringOffset), old.dynsyms.val[k]? = some g ∧ old.name_offsets.val[k]? = some place ∧
      Seated new n g place old.versym.val[k+1]?) ∨
    ∃ (k : Nat) (a : CopyAlias) (s : bald_input_types.DynamicSymbolId), old.aliases.val[k]? = some a ∧ symbol s = n ∧ { a with index := s } ∈ new.aliases.val ∧
      new.versym.val[n]? = old.versym.val[old.dynsyms.val.length+k+1]? := by
  rw [as_many h] at le
  obtain ⟨q,rfl⟩ : ∃ q, n = q+1 := ⟨n-1,by omega⟩
  by_cases low : e q < old.dynsyms.val.length
  · have g_ := List.getElem?_eq_getElem low
    have name_ := List.getElem?_eq_getElem (show e q < old.name_offsets.val.length by omega)
    exact .inl ⟨e q,_,_,g_,name_,seat_of h le g_ name_⟩
  · obtain ⟨a,s,was,s_,mem⟩ := h.copy q le (by omega)
    exact .inr ⟨_,a,s,was,s_,mem,by rw [h.version q le,Nat.add_sub_cancel' (by omega)]⟩

#print axioms seated
#print axioms copy_seated
#print axioms all_from
end SeatedSymbols
