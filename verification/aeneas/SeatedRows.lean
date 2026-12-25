import ClaimedSymbols
import ListedSymbols
import RowConditions
import SpelledNames

/-! `RowConditions` says what Bald's rows for each kind of symbol mean if they are at a place in the file with their names. Here the place
comes from layout and the writer of the table: the row of a symbol in the file is the one that `Records::entry` makes for it. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open SystemLink.Stages (LoadedTables)
open WrittenSymbols (Tables Written)
open SeatedSymbols (count)
open ClaimedSymbols (Filed Made seen empty)
open RowConditions (Seat)
open bald_output_dyn_entry (Records)
namespace SeatedRows

variable {σ : Type} [bald_output_dyn_entry.Foreign σ] [bald_output_dyn_entry.Calls σ]

/-- One row in the translations of two crates. -/
structure Like (s : WrittenSymbols.Sym) (s' : bald_output_dyn_entry.bald_elf_abi.Sym) : Prop where
  name_ : s.st_name = s'.st_name
  info : s.st_info = s'.st_info
  other : s.st_other = s'.st_other
  place : s.st_shndx = s'.st_shndx
  value : s.st_value = s'.st_value
  size : s.st_size = s'.st_size

/-- The writer makes the row of a symbol with `Records::entry`. -/
def Entry (r : Records (σ := σ)) (g : bald_layout_dyn_gnu_order.bald_input_types.GlobalId) (place : bald_layout_dyn_gnu_order.bald_layout_types.DynStringOffset)
    (s : WrittenSymbols.Sym) : Prop := ∃ s', Records.entry r g place = ok (.Ok s') ∧ Like s s'

theorem same_row {s : WrittenSymbols.Sym} {s' : bald_output_dyn_entry.bald_elf_abi.Sym} (h : Like s s') : seen s = RowConditions.stored s' := by
  unfold seen RowConditions.stored
  rw [h.name_,h.info,h.other,h.place,h.value,h.size]

variable {M S : Type} {inst : bald_output_dyn_symbols.MakeRows M S}
  {old new : Tables} {f : M} {t : LoadedTables} {table : List WrittenSymbols.Sym} {strings : List Std.U8}
  {Makes : bald_layout_dyn_gnu_order.bald_input_types.GlobalId → bald_layout_dyn_gnu_order.bald_layout_types.DynStringOffset → WrittenSymbols.Sym → Prop}

/-- A row in the file, with the name that starts at its place in the strings. -/
theorem seat {numbers : List Std.U16} (filed : Filed t table strings numbers) {k n : Nat} {s : WrittenSymbols.Sym} {s' : bald_output_dyn_entry.bald_elf_abi.Sym}
    (made : Made inst old new f Makes t table k n s) (like : Like s s') {text : List Nat} (named : NameText.Named strings (UScalar.val (ty := .U32) s'.st_name) text) :
    Seat t (empty :: table.map seen) (t.view.string t.bytes) (numbers.map (·.val)) n s' text where
  tables := ClaimedSymbols.filed_stored filed
  row := by rw [made.row,same_row like]
  name_ := ClaimedSymbols.name_read filed named
  each := ClaimedSymbols.numbers_small
  later := made.later

/-- Symbol `k` of layout's order has the row that `Records::entry` makes from its own name, and its own version number. -/
theorem ordinary (r : Records (σ := σ)) (filed : Filed t table strings new.versym.val) {k n : Nat} {s : WrittenSymbols.Sym} (low : k < old.dynsyms.val.length)
    (made : Made inst old new f (Entry r) t table k n s) : ∃ g place s', old.dynsyms.val[k]? = some g ∧ old.name_offsets.val[k]? = some place ∧
      Records.entry r g place = ok (.Ok s') ∧ Like s s' ∧ (new.versym.val.map (·.val))[n]? = (old.versym.val[k+1]?).map (·.val) ∧
      ∀ text, NameText.Named strings (UScalar.val (ty := .U32) place) text →
        Seat t (empty :: table.map seen) (t.view.string t.bytes) (new.versym.val.map (·.val)) n s' text := by
  obtain ⟨g,place,g_,place_,⟨s',ran,like⟩,-⟩ := made.holds.usual low
  refine ⟨g,place,s',g_,place_,ran,like,by rw [List.getElem?_map,made.holds.version],fun text named => seat filed made like ?_⟩
  rw [ListedSymbols.own_name r g place _ ran s' rfl]; exact named

/-- What `RowConditions` proves about a symbol's entry holds for its row in the file. -/
theorem met (r : Records (σ := σ)) {k n : Nat} {s : WrittenSymbols.Sym} (low : k < old.dynsyms.val.length)
    (made : Made inst old new f (Entry r) t table k n s) {Q : bald_output_dyn_entry.bald_elf_abi.Sym → Prop}
    (holds : ∀ g place, old.dynsyms.val[k]? = some g → old.name_offsets.val[k]? = some place → Gives (Records.entry r g place) fun x => ∀ s, x = .Ok s → Q s) :
    ∃ s', Like s s' ∧ Q s' := by
  obtain ⟨g,place,g_,place_,⟨s',ran,like⟩,-⟩ := made.holds.usual low
  exact ⟨s',like,holds g place g_ place_ _ ran s' rfl⟩

/-- The names in the file, from those that layout put into its table for the symbols and for the other names of copied variables. -/
theorem names_read (r : Records (σ := σ)) {places : List (List Nat)} (offsets : old.name_offsets.val.length = old.dynsyms.val.length)
    (spelled : SpelledNames.Spelled strings (old.name_offsets.val ++ old.aliases.val.map (·.«name»)) places)
    (other : ∀ b s, inst.of_alias f b = ok (.Ok s) → s.st_name = b.«name») {k n : Nat} {s : WrittenSymbols.Sym} (lt : k < count old)
    (made : Made inst old new f (Entry r) t table k n s) : ∃ text, places[k]? = some text ∧ NameText.Named strings (seen s).name text := by
  have lt : k < old.dynsyms.val.length + old.aliases.val.length := lt
  have some_ : k < places.length := by rw [← spelled.count]; simp only [List.length_append,List.length_map]; omega
  refine ⟨_,List.getElem?_eq_getElem some_,spelled.each k s.st_name _ ?_ (List.getElem?_eq_getElem some_)⟩
  by_cases low : k < old.dynsyms.val.length
  · obtain ⟨g,place,-,place_,⟨s',ran,like⟩,-⟩ := made.holds.usual low
    rw [List.getElem?_append_left (by omega),place_,like.name_,ListedSymbols.own_name r g place _ ran s' rfl]
  · obtain ⟨a,b,i,a_,same,-,ran⟩ := made.holds.other (by omega)
    rw [List.getElem?_append_right (by omega),offsets,List.getElem?_map,a_,other b s ran,same.name_]; rfl

#print axioms names_read
#print axioms seat
#print axioms ordinary
#print axioms met
end SeatedRows
