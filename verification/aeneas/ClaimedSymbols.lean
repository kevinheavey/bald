import WrittenSymbols
import SystemLinkSymbolRows
import NameText
import LoaderText

/-! From the rows of `.dynsym`, the strings and the version numbers of one link to the conditions of `TablesClaim` about symbols: if the row
of every symbol says what the claim asks for this symbol, then the conditions hold for the file. -/
open Aeneas Aeneas.Std
open SystemLink (View)
open SystemLink.VersionBytes (Has)
open SystemLink.Stages SystemLink.SymbolRows
open Relr Relr.Mapping
open WrittenSymbols
open SeatedSymbols (count)
open bald_layout_dyn_gnu_order.bald_input_types (GlobalId)
open bald_layout_dyn_gnu_order.bald_layout_types (DynStringOffset)
namespace ClaimedSymbols

/-- A row as the claim's reader sees it. -/
def seen (s : Sym) : Row := ⟨UScalar.val (ty := .U32) s.st_name,s.st_info.val,s.st_other.val,s.st_shndx.val,s.st_value.val,s.st_size.val⟩

theorem small (s : Sym) : (seen s).Small := by
  unfold Row.Small seen
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> scalar_tac

/-- The empty first row. -/
def empty : Row := ⟨0,0,0,0,0,0⟩

/-- A file with these symbols, strings and version numbers. -/
structure Filed (t : LoadedTables) (table : List Sym) (strings : List Std.U8) (numbers : List Std.U16) : Prop where
  machine : t.view.machine = .x86
  layout : layoutOk t.view.segments t.bytes.size = true
  symbols : ∃ first off, t.view.tags.lookup 6 = some first ∧ mapRange t.view.segments t.bytes.size first (24*(table.length+1)) = some off ∧
    Has t.bytes off ((empty :: table.map seen).flatMap Row.bytes)
  strings_ : ∃ first off, t.view.tags.lookup 5 = some first ∧ mapRange t.view.segments t.bytes.size first 1 = some off ∧ Has t.bytes off (strings.map UScalar.val)
  versions : numbers = [] ∧ t.view.tags.lookup 0x6ffffff0 = none ∨ numbers.length = table.length+1 ∧ ∃ first off, t.view.tags.lookup 0x6ffffff0 = some first ∧
    mapRange t.view.segments t.bytes.size first (Dynamic.Writer.symbols (numbers.map (·.val))).length = some off ∧ Has t.bytes off (Dynamic.Writer.symbols (numbers.map (·.val)))

variable {t : LoadedTables} {table : List Sym} {strings : List Std.U8} {numbers : List Std.U16}

theorem filed_stored (h : Filed t table strings numbers) : Stored t (empty :: table.map seen) (t.view.string t.bytes) (numbers.map (·.val)) where
  machine := h.machine
  layout := h.layout
  symbols := by simpa using h.symbols
  strings := fun _ _ => rfl
  versions := by simpa using h.versions

theorem numbers_small : ∀ n ∈ numbers.map (·.val), n < 2^16 := by
  intro n mem
  obtain ⟨x,-,rfl⟩ := List.mem_map.1 mem
  exact UScalar.hBounds x

/-- The reader finds a name that starts at this place in the strings. -/
theorem name_read (h : Filed t table strings numbers) {place : Nat} {text : List Nat} (named : NameText.Named strings place text) :
    t.view.string t.bytes place = some text := by
  obtain ⟨first,off,tag_,mapped,has⟩ := h.strings_
  obtain ⟨rest,is,clean⟩ := named
  have here : Has t.bytes (off+place) (text ++ [0]) := by
    have some_ : place < strings.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at is
      simp at is
    have whole : strings.map UScalar.val = (strings.take place).map UScalar.val ++ (text ++ [0]) ++ rest := by
      conv_lhs => rw [← List.take_append_drop place strings,List.map_append,is]
      simp
    rw [whole] at has
    have := has.part
    rwa [List.length_map,List.length_take,Nat.min_eq_left (by omega)] at this
  unfold View.string View.offset
  simp only [tag_,mapped,Option.bind_eq_bind,Option.bind_some]
  exact congrArg some (LoaderText.text_here here clean)

variable {M S : Type} {inst : bald_output_dyn_symbols.MakeRows M S}
  {old new : Tables} {f : M} {Makes : GlobalId → DynStringOffset → Sym → Prop}

/-- Row `n` of the file is `s`, which the writer made for symbol `k`. -/
structure Made {M S : Type} (inst : bald_output_dyn_symbols.MakeRows M S) (old new : Tables) (f : M)
    (Makes : GlobalId → DynStringOffset → Sym → Prop) (t : LoadedTables) (table : List Sym) (k n : Nat) (s : Sym) : Prop where
  row : (empty :: table.map seen)[n]? = some (seen s)
  later : n ≠ 0
  holds : Holds inst old new f Makes k n s

/-- What `written` says about the rows of the file. -/
def Rowed {M S : Type} (inst : bald_output_dyn_symbols.MakeRows M S) (old new : Tables) (f : M)
    (Makes : GlobalId → DynStringOffset → Sym → Prop) (table : List Sym) (row : Nat → Nat) : Prop :=
  (∀ n, 0 < n → n ≤ count old → ∃ k < count old, row k = n) ∧
    ∀ k < count old, 0 < row k ∧ row k ≤ count old ∧ ∃ s, table[row k-1]? = some s ∧ Holds inst old new f Makes k (row k) s

theorem Rowed.made {row : Nat → Nat} (h : Rowed inst old new f Makes table row) {k : Nat} (lt : k < count old) :
    ∃ s, Made inst old new f Makes t table k (row k) s := by
  obtain ⟨pos,-,s,at_,holds⟩ := h.2 k lt
  obtain ⟨n,n_⟩ : ∃ n, row k = n+1 := ⟨row k-1,by omega⟩
  rw [n_,Nat.add_sub_cancel] at at_
  exact ⟨s,by rw [n_]; simp [at_],by omega,holds⟩

/-- The conditions about symbols hold if each symbol meets its own. The lists `offers_`, `copies_` and `requests_` say which symbols of layout's order
the claim's lists are about. -/
theorem claimed (filed : Filed t table strings numbers) {row : Nat → Nat} (long : table.length = count old) (rowed : Rowed inst old new f Makes table row)
    (names : ∀ k < count old, ∀ s, Made inst old new f Makes t table k (row k) s → ∃ text, NameText.Named strings (seen s).name text)
    (w : Wanted) (q : Rows) {offers_ copies_ requests_ : List Nat} (some_ : ∀ k ∈ offers_ ++ copies_ ++ requests_, k < count old)
    (lists : q.offers = offers_.map row ∧ q.copies = copies_.map row ∧ q.requests = requests_.map row) (all_ : q.count = count old+1)
    (sizes : w.offers.length = offers_.length ∧ w.copies.length = copies_.length ∧ w.requests.length = requests_.length)
    (offers : ∀ (j : Nat) o k s, w.offers[j]? = some o → offers_[j]? = some k → Made inst old new f Makes t table k (row k) s → t.offers o (row k) = true)
    (copies : ∀ (j : Nat) o k s, w.copies[j]? = some o → copies_[j]? = some k → Made inst old new f Makes t table k (row k) s → t.copies o (row k) = true)
    (requests : ∀ (j : Nat) o k s, w.requests[j]? = some o → requests_[j]? = some k → Made inst old new f Makes t table k (row k) s → t.asks o (row k) = true)
    (unused : ∀ k < count old, k ∉ requests_ → ∀ s, Made inst old new f Makes t table k (row k) s → s.st_shndx.val = 0 → s.st_value.val = 0)
    (harmless : ∀ k < count old, k ∉ offers_ ++ copies_ → ∀ s, Made inst old new f Makes t table k (row k) s → s.st_shndx.val ≠ 0 →
      ∀ y, t.symbol (row k) = some y → t.harmless w.versions (Std.HashSet.ofList w.others) (row k) y = true) :
    ∀ part ∈ ["exports","copied variables","requests","other symbols","rows"], (part,true) ∈ w.parts q t := by
  have file := filed_stored filed
  have rows_ : (empty :: table.map seen).length = count old+1 := by simp [long]
  have one {l : List Nat} {j i : Nat} (in_ : ∀ k ∈ l, k < count old) (at_ : (l.map row)[j]? = some i) :
      ∃ k s, l[j]? = some k ∧ i = row k ∧ Made inst old new f Makes t table k (row k) s := by
    rw [List.getElem?_map] at at_
    obtain ⟨k,k_,is⟩ := Option.map_eq_some_iff.1 at_
    obtain ⟨s,made⟩ := rowed.made (t := t) (in_ k (List.mem_of_getElem? k_))
    exact ⟨k,s,k_,is.symm,made⟩
  obtain ⟨e1,e2,e3,e4⟩ := lists_right w q t (by rw [lists.1,lists.2.1,lists.2.2]; simpa using sizes)
    (fun j o i o_ i_ => by
      rw [lists.1] at i_
      obtain ⟨k,s,k_,rfl,made⟩ := one (fun k mem => some_ k (by simp [mem])) i_
      exact offers j o k s o_ k_ made)
    (fun j o i o_ i_ => by
      rw [lists.2.1] at i_
      obtain ⟨k,s,k_,rfl,made⟩ := one (fun k mem => some_ k (by simp [mem])) i_
      exact copies j o k s o_ k_ made)
    (fun j o i o_ i_ => by
      rw [lists.2.2] at i_
      obtain ⟨k,s,k_,rfl,made⟩ := one (fun k mem => some_ k (by simp [mem])) i_
      exact requests j o k s o_ k_ made)
    (fun i mem => by
      rw [lists.1,lists.2.1,lists.2.2,← List.map_append,← List.map_append] at mem
      obtain ⟨k,listed,rfl⟩ := List.mem_map.1 mem
      have := (rowed.2 k (some_ k listed)).2.1
      omega)
  -- Which symbol a row belongs to.
  have whose {i : Nat} {r : Row} (later : i ≠ 0) (at_ : (empty :: table.map seen)[i]? = some r) :
      ∃ k < count old, ∃ s, row k = i ∧ r = seen s ∧ Made inst old new f Makes t table k (row k) s := by
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    obtain ⟨k,k_,rfl⟩ := rowed.1 i (by omega) (by omega)
    obtain ⟨s,made⟩ := rowed.made (t := t) k_
    have := made.row
    rw [at_,Option.some.injEq] at this
    exact ⟨k,k_,s,rfl,this,made⟩
  have e5 := others_right file w q (by rw [all_,rows_]) (fun r mem => by
      rcases List.mem_cons.1 mem with rfl | mem
      · unfold Row.Small empty; simp
      · obtain ⟨s,-,rfl⟩ := List.mem_map.1 mem; exact small s)
    (fun r mem => by
      obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
      by_cases later : i = 0
      · subst later
        obtain rfl : empty = r := by simpa using at_
        obtain ⟨first,off,tag_,mapped,-⟩ := filed.strings_
        unfold View.string View.offset
        simp [tag_,mapped]
      · obtain ⟨k,k_,s,-,rfl,made⟩ := whose later at_
        obtain ⟨text,named⟩ := names k k_ s made
        rw [name_read filed named]; rfl) numbers_small
    (fun i r later at_ => by
      obtain ⟨k,k_,s,rfl,rfl,made⟩ := whose later at_
      unfold Accounted
      by_cases zero : (seen s).place = 0
      · rw [ite_eq_left zero]
        by_cases listed : k ∈ requests_
        · exact .inl (by rw [lists.2.2]; exact List.mem_map.2 ⟨k,listed,rfl⟩)
        · exact .inr (unused k k_ listed s made zero)
      · rw [ite_eq_right zero]
        by_cases listed : k ∈ offers_ ++ copies_
        · exact .inl (by rw [lists.1,lists.2.1,← List.map_append]; exact List.mem_map.2 ⟨k,listed,rfl⟩)
        · exact .inr (harmless k k_ listed s made zero))
  intro part mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> assumption

#print axioms filed_stored
#print axioms name_read
#print axioms claimed
end ClaimedSymbols
