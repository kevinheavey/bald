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

namespace SeatedRows
open SystemLink.Stages (Wanted)
open SystemLink.SymbolRows (SelectionRows SymbolsRight row_read)
open WrittenSymbols (Sym Reads Same)
open bald_output_dyn_symbols (MakeRows fill_runs)

variable {σ : Type} [bald_output_dyn_entry.Foreign σ] [bald_output_dyn_entry.Calls σ]
  {M S : Type} {inst : MakeRows M S} {old new : Tables} {f : M} {t : LoadedTables}
  {table : List Sym} {strings : List Std.U8} {texts : List (List Nat)} {r : Records (σ := σ)}

/-- `RecordRows::ordinary` takes its result from `Records::at`. Slot recording can change
the slots but never the symbol. The two translations have distinct Rust types. -/
theorem reads_of_at
    (globals : r.dynamic.dynsyms.val = new.dynsyms.val)
    (offsets : r.dynamic.dynsym_name_offs.val = new.name_offsets.val)
    (called : ∀ position index o o' s, inst.ordinary f position index o = ok (.Ok s,o') →
      ∃ s', Records.at r position = ok (.Ok s') ∧ Like s s') :
    Reads inst new f (Entry r) := by
  intro position index o o' s made
  obtain ⟨s',ran,like⟩ := called position index o o' s made
  obtain ⟨g,place,g_,place_,entry⟩ := ListedSymbols.listed r position _ ran s' rfl
  rw [globals] at g_
  rw [offsets] at place_
  exact ⟨g,place,g_,place_,s',entry,like⟩

/-- Numbering available before the writer runs. The default is unreachable on selected globals. -/
def number (old new : Tables) (k : Nat) : Nat :=
  (((old.dynsyms.val[k]?).bind (ExportRows.rowAt new.map)).map ExportRows.symbol).getD 0

theorem numbered {k n : Nat} {s : Sym} (made : Made inst old new f (Entry r) t table k n s)
    (low : k < old.dynsyms.val.length) : number old new k = n := by
  obtain ⟨g,place,g_,-,-,seat_⟩ := made.holds.usual low
  obtain ⟨idx,found,is⟩ := seat_.found
  simp [number,g_,found,is]

/-- The row of an ordinary symbol has its original text and version, even after sorting. -/
def AtSymbol (r : Records (σ := σ)) (old : Tables) (texts : List (List Nat)) (t : LoadedTables)
    (k : Nat) (text : List Nat) (check : Nat → Prop) : Prop :=
  k < old.dynsyms.val.length ∧ texts[k]? = some text ∧
  ∀ g place, old.dynsyms.val[k]? = some g → old.name_offsets.val[k]? = some place →
    Gives (Records.entry r g place) fun x => ∀ sym, x = .Ok sym →
      ∀ {rows names numbers i}, Seat t rows names numbers i sym text →
        numbers[i]? = (old.versym.val[k+1]?).map (·.val) → check i

theorem at_symbol (filed : Filed t table strings new.versym.val)
    (spelled : SpelledNames.Spelled strings (ExportTable.names old) texts)
    {k n : Nat} {s : Sym} (made : Made inst old new f (Entry r) t table k n s)
    {text : List Nat} {check : Nat → Prop} (h : AtSymbol r old texts t k text check) : check n := by
  obtain ⟨low,named,holds⟩ := h
  obtain ⟨g,place,s',g_,place_,ran,-,version,here⟩ := ordinary r filed low made
  have lt := (List.getElem?_eq_some_iff.mp place_).1
  exact holds g place g_ place_ _ ran s' rfl (here text (spelled.each k place text
    (by unfold ExportTable.names; rw [List.getElem?_append_left lt,place_]) named)) version

/-- Links where every row after the first belongs to a selected global, before the GNU hash
permutation. This excludes extra aliases and unlisted definitions. A copy can be a selected global. -/
structure Selected (r : Records (σ := σ)) (old : Tables) (texts : List (List Nat)) (t : LoadedTables)
    (p : SelectionRows) : Prop where
  covers : ∀ k, k ∈ p.keys ↔ k < count old
  offers : ∀ k o, (k,o) ∈ p.exports → AtSymbol r old texts t k o.name (fun i => t.offers o i = true)
  copies : ∀ k o, (k,o) ∈ p.copies → AtSymbol r old texts t k o.name (fun i => t.copies o i = true)
  asks : ∀ k o, (k,o) ∈ p.requests → AtSymbol r old texts t k o.name (fun i => t.asks o i = true)

/-- Use just one permutation, file and symbol writer for all three lists. -/
theorem selected (filed : Filed t table strings new.versym.val)
    (offsets : old.name_offsets.val.length = old.dynsyms.val.length)
    (spelled : SpelledNames.Spelled strings (ExportTable.names old) texts)
    (other : ∀ b s, inst.of_alias f b = ok (.Ok s) → s.st_name = b.«name»)
    {p : SelectionRows} (chosen : Selected r old texts t p) {w : Wanted} (wanted : p.matchesWanted w)
    {row : Nat → Nat} (long : table.length = count old)
    (rowed : ClaimedSymbols.Rowed inst old new f (Entry r) table row) :
    SymbolsRight w (p.rows (number old new) (count old)) t := by
  have inside : ∀ k ∈ p.keys, k < count old := fun k => (chosen.covers k).mp
  have checked : p.Checked t row := by
    constructor
    · intro k o mem
      obtain ⟨s,made⟩ := rowed.made (t := t) (inside k (by simp [SelectionRows.keys]; exact .inl ⟨o,mem⟩))
      exact at_symbol filed spelled made (chosen.offers k o mem)
    · intro k o mem
      obtain ⟨s,made⟩ := rowed.made (t := t) (inside k (by simp [SelectionRows.keys]; exact .inr (.inl ⟨o,mem⟩)))
      exact at_symbol filed spelled made (chosen.copies k o mem)
    · intro k o mem
      obtain ⟨s,made⟩ := rowed.made (t := t) (inside k (by simp [SelectionRows.keys]; exact .inr (.inr ⟨o,mem⟩)))
      exact at_symbol filed spelled made (chosen.asks k o mem)
  have same : ∀ k ∈ p.keys, number old new k = row k := by
    intro k mem
    obtain ⟨s,made⟩ := rowed.made (t := t) (inside k mem)
    apply numbered made
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨⟨a,o⟩,h,rfl⟩ := List.mem_map.mp mem
        exact (chosen.offers a o h).1
      · obtain ⟨⟨a,o⟩,h,rfl⟩ := List.mem_map.mp mem
        exact (chosen.copies a o h).1
    · obtain ⟨⟨a,o⟩,h,rfl⟩ := List.mem_map.mp mem
      exact (chosen.asks a o h).1
  have eq : p.rows (number old new) (count old) = p.rows row (count old) := by
    unfold SelectionRows.rows
    congr 1 <;> apply List.map_congr_left <;> intro k mem <;> apply same <;>
      simp only [SelectionRows.keys,List.mem_append] <;> grind
  rw [eq]
  have named := fun k (lt : k < count old) s (made : Made inst old new f (Entry r) t table k (row k) s) =>
    names_read r offsets spelled other lt made
  have account (k : Nat) (lt : k < count old) (s : Sym) (made : Made inst old new f (Entry r) t table k (row k) s) :
      (((seen s).place != 0) = true → k ∈ p.exports.map Prod.fst ++ p.copies.map Prod.fst) ∧
      (((seen s).place != 0) = false → k ∈ p.requests.map Prod.fst) := by
    obtain ⟨text,-,name_⟩ := named k lt s made
    have read := (row_read (ClaimedSymbols.filed_stored filed) made.row (ClaimedSymbols.small s)
      (ClaimedSymbols.name_read filed name_) ClaimedSymbols.numbers_small).1
    exact p.accounted checked ((chosen.covers k).mpr lt) read
  refine ClaimedSymbols.claimed filed (offers_ := p.exports.map Prod.fst) (copies_ := p.copies.map Prod.fst)
    (requests_ := p.requests.map Prod.fst) long rowed (fun k lt s made => ?_) w _ inside ⟨rfl,rfl,rfl⟩ rfl
    (by simp [wanted.1,wanted.2.1,wanted.2.2]) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨text,-,h⟩ := named k lt s made
    exact ⟨text,h⟩
  · intro j o k s obj idx _
    rw [wanted.1] at obj
    exact checked.exports k o (SelectionRows.pair obj idx)
  · intro j o k s obj idx _
    rw [wanted.2.1] at obj
    exact checked.copies k o (SelectionRows.pair obj idx)
  · intro j o k s obj idx _
    rw [wanted.2.2] at obj
    exact checked.requests k o (SelectionRows.pair obj idx)
  · intro k lt no s made zero
    exact absurd ((account k lt s made).2 (by simp [seen,zero])) no
  · intro k lt no s made nonzero
    exact absurd ((account k lt s made).1 (by simp [seen,nonzero])) no

open SystemLink.Stages (Rows Arrangement Room TablesClaim Fits Alike dynamicSection)
open SystemLink.SymbolRows (Rest)

/-- Evidence about a single successful link. Layout's map fixes the row numbers before writing.
The arrays read by `Records.at` are the arrays returned by `order`, and the file contains the
very slice returned by `fill_runs`. -/
inductive Run (w : Wanted) : Rows → LoadedTables → Prop where
  | made {σ M S : Type} [bald_output_dyn_entry.Foreign σ] [bald_output_dyn_entry.Calls σ]
      {inst : MakeRows M S} {r : Records (σ := σ)} {old new : Tables} {texts : List (List Nat)}
      {sysv gnu : Bool} {sortPar : bald_par.Par} {p : SelectionRows} {t : LoadedTables}
      (pre : ExportTable.Given old sysv)
      (sorted : bald_layout_dyn_gnu_order.order sortPar old gnu sysv = ok new)
      (spelled : SpelledNames.Spelled old.dynstr.val (ExportTable.names old) texts)
      (par : bald_par.Par) (rows : Slice Sym) (aliases : Slice Written) (f : M)
      (runs : Slice (core.result.Result (alloc.vec.Vec S) bald_output_dyn_symbols.anyhow.Error))
      (same : List.Forall₂ Same aliases.val new.aliases.val)
      (globals : r.dynamic.dynsyms.val = new.dynsyms.val)
      (offsets : r.dynamic.dynsym_name_offs.val = new.name_offsets.val)
      (called : ∀ position index o o' s, inst.ordinary f position index o = ok (.Ok s,o') →
        ∃ s', Records.at r position = ok (.Ok s') ∧ Like s s')
      (other : ∀ b s, inst.of_alias f b = ok (.Ok s) → s.st_name = b.«name»)
      (size : rows.val.length = count new) (many : runs.val.length = (rows.val.length+4095)/4096)
      (wanted : p.matchesWanted w)
      (out : Slice Sym × Slice (core.result.Result (alloc.vec.Vec S) bald_output_dyn_symbols.anyhow.Error))
      (ran : fill_runs inst par rows aliases f runs = ok out)
      (fine : ∀ x ∈ out.2.val, ∃ slots, x = .Ok slots)
      (filed : Filed t out.1.val old.dynstr.val new.versym.val)
      (chosen : Selected r old texts t p) : Run w (p.rows (number old new) (count old)) t

theorem from_run {w : Wanted} {q : Rows} (run : Run w q t) : SymbolsRight w q t := by
  cases run with
  | @made σ M S foreign_ calls inst r old new texts sysv gnu sortPar p t pre sorted spelled par rows aliases f runs same globals offsets
      called other size many wanted out ran fine filed chosen =>
    obtain ⟨e,ordered⟩ := ExportTable.ordered sortPar old gnu sysv pre new sorted
    have small : count new < Std.Usize.max := by
      rw [SeatedSymbols.as_many ordered]
      have bound : count old + 1 < 2^32 := pre.small
      have cap : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
      omega
    have reads := reads_of_at globals offsets called
    obtain ⟨long,row,rowed⟩ := WrittenSymbols.written inst ordered pre.offsets (Entry r) par rows aliases f runs same reads size small many out ran fine
    exact selected filed pre.offsets spelled other chosen wanted long rowed

/-- What remains to obtain `TablesClaim`: exhibit the run in the loaded file, the other
fourteen checks on those same tables, and the independent frame and success properties. -/
theorem tables_claim {Early Late : Type} {describes : Early → Late → Wanted → Prop}
    {arrange : Early → Option Arrangement} {write : Early → Late → List (Nat × Room) → ByteArray → Option ByteArray}
    (reads : ∀ e l w a rooms segments b c d dynamic, describes e l w → (∀ part ∈ w.limits, part.2 = true) → arrange e = some a →
      Fits a.sizes rooms segments b.size = true → write e l rooms b = some c → Alike rooms c d → rooms.lookup dynamicSection = some dynamic →
      ∃ t, LoadedTables.read d segments ⟨2,dynamic.offset,dynamic.address,dynamic.size,dynamic.size⟩ = .ok t ∧
        Run w a.rows t ∧ Rest w a.rows t)
    (apart : ∀ e l rooms b c, write e l rooms b = some c → c.size = b.size ∧
      ∀ i, (∀ r ∈ rooms, i < r.2.offset ∨ r.2.offset+r.2.size ≤ i) → Relr.Elf.bytes c i = Relr.Elf.bytes b i)
    (complete : ∀ e l w, describes e l w → (∀ part ∈ w.limits, part.2 = true) → ∃ a, arrange e = some a ∧ (a.sizes.lookup dynamicSection).isSome ∧
      ∀ rooms segments b, Fits a.sizes rooms segments b.size = true → (write e l rooms b).isSome) :
    TablesClaim describes arrange write where
  sound := by
    intro e l w a rooms segments b c d dynamic desc limits arranged fits wrote alike room
    obtain ⟨t,read,run,rest⟩ := reads e l w a rooms segments b c d dynamic desc limits arranged fits wrote alike room
    exact ⟨t,read,SystemLink.SymbolRows.says (from_run run) rest⟩
  apart := apart
  complete := complete

#print axioms tables_claim
#print axioms reads_of_at
#print axioms numbered
open bald_output_dyn_entry.bald_resolve_types (Global)
open SystemLink.Stages (Offer Asked Copied)
open SystemLink.SymbolRows (Numbered tag)

/-- The selection of a global, its name and its position before sorting. -/
structure Source (r : Records (σ := σ)) (old : Tables) (texts : List (List Nat)) (k : Nat) (text : List Nat)
    (id : Std.U32) (g : Global (σ := σ)) : Prop where
  global : old.dynsyms.val[k]? = some id
  named : texts[k]? = some text
  plain : DynamicRows.Plain r id
  resolved : r.resolution.globals.val[id.val]? = some g

/-- Look up the version at the original position. -/
def version (old : Tables) (k : Nat) : Option Nat := (old.versym.val[k+1]?).map (·.val)

variable {k : Nat} {id : Std.U32} {g : Global (σ := σ)}

/-- At a real row an absent number means that the entire version table is absent. -/
theorem no_numbers {rows names numbers i sym text} (seat : Seat t rows names numbers i sym text)
    (none_ : numbers[i]? = none) : numbers = [] := by
  rcases seat.tables.versions with h | h
  · exact h.1
  have lt := (List.getElem?_eq_some_iff.mp seat.row).1
  rw [List.getElem?_eq_getElem (by rw [h.1]; exact lt)] at none_
  contradiction

/-- Transport the original version once for all exported definitions. -/
theorem Source.exported {o : Offer} (src : Source r old texts k o.name id g)
    (numbered_ : Numbered t (old.versym.val.map (·.val)) (k+1) o.tag)
    (holds : ∀ place, Gives (Records.entry r id place) fun x => ∀ sym, x = .Ok sym →
      ∀ {rows names numbers i}, Seat t rows names numbers i sym o.name →
        Numbered t numbers i o.tag → t.offers o i = true) :
    AtSymbol r old texts t k o.name (fun i => t.offers o i = true) := by
  refine ⟨(List.getElem?_eq_some_iff.mp src.global).1,src.named,?_⟩
  intro a place a_ _ x ran sym eq rows names numbers i seat ver
  have same : id = a := Option.some.inj (src.global.symm.trans a_)
  subst a
  apply holds place x ran sym eq seat
  rw [← List.getElem?_map] at ver
  unfold Numbered at numbered_ ⊢
  split at numbered_
  · rename_i empty_
    rw [empty_] at ver
    rw [ite_eq_left (no_numbers seat ver)]
    exact numbered_
  · obtain ⟨n,at_,rest⟩ := numbered_
    rw [at_] at ver
    rw [ite_eq_right (show numbers ≠ [] by intro h; simp [h] at ver)]
    exact ⟨n,ver,rest⟩

/-- A fixed global, including one with a version. -/
theorem selected_fixed {o : Offer} (src : Source r old texts k o.name id g)
    {v size kind b} (def_ : g.def = .Absolute v size kind b) (type_ : kind.val < 16)
    (binding : o.binding = 1) (kind_ : o.kind = kind.val) (seen_ : o.visibility = g.visibility.val % 4)
    (size_ : o.size = size.val) (value : o.value = v.val) (moves : o.moves = false)
    (numbered_ : Numbered t (old.versym.val.map (·.val)) (k+1) o.tag) :
    AtSymbol r old texts t k o.name (fun i => t.offers o i = true) := by
  apply src.exported numbered_
  intro place x ran sym eq rows names numbers i seat ver
  exact RowConditions.fixed_offers r id place g src.plain src.resolved def_ type_ x ran sym eq o seat binding kind_ seen_ size_ value moves ver

open bald_output_dyn_entry.bald_resolve_types (TLS_COMMON)
open DynamicRows (value)

/-- A tentative definition in ordinary storage. -/
theorem selected_common {o : Offer} (src : Source r old texts k o.name id g)
    {size align} (def_ : g.def = .Common size align) (ordinary : g.tls &&& TLS_COMMON = 0#u8)
    (real : r.common_shndx ≠ 0#u16) (moves : r.common_shndx ≠ 0xfff1#u16)
    (binding : o.binding = 1) (kind : ∀ b, Global.common_type g r.dynamic.lld = ok b → o.kind = b.val ∧ b.val < 16)
    (vis : o.visibility = g.visibility.val % 4) (size_ : o.size = size.val)
    (addr : o.value = (value r id).val) (fixed : o.fixed = false)
    (numbered_ : Numbered t (old.versym.val.map (·.val)) (k+1) o.tag) :
    AtSymbol r old texts t k o.name (fun i => t.offers o i = true) := by
  apply src.exported numbered_
  intro place x ran sym eq rows names numbers i seat ver
  exact RowConditions.common_offers r id place g src.plain src.resolved def_ ordinary real moves x ran sym eq
    o seat binding kind vis size_ addr fixed ver

/-- A tentative definition in the thread-local block. -/
theorem selected_thread {o : Offer} (src : Source r old texts k o.name id g)
    {size align} (def_ : g.def = .Common size align) (thread : g.tls &&& TLS_COMMON ≠ 0#u8)
    (sections : ∀ n ∈ r.sec_shndx.val, n ≠ 0#u16) (inside : ∃ s ∈ r.layout.sections.outsecs.val, CopiedRows.Holds s (value r id))
    (binding : o.binding = 1) (kind : o.kind = 6) (vis : o.visibility = g.visibility.val % 4) (size_ : o.size = size.val)
    (addr : o.value = (core.num.U64.wrapping_sub (value r id) ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64)).val)
    (numbered_ : Numbered t (old.versym.val.map (·.val)) (k+1) o.tag) :
    AtSymbol r old texts t k o.name (fun i => t.offers o i = true) := by
  apply src.exported numbered_
  intro place x ran sym eq rows names numbers i seat ver
  exact RowConditions.thread_common_offers r id place g src.plain src.resolved def_ thread sections inside x ran sym eq
    o seat binding kind vis size_ addr ver

/-- For a definition in a section, dispatch on the type in the input symbol. Both cases
use the same relaxation, binding and visibility, but an indirect function can name its PLT entry. -/
theorem selected_section {o : Offer} (src : Source r old texts k o.name id g)
    {s : bald_output_dyn_entry.bald_input_types.InputSymbolId} (def_ : g.def = .Section s)
    {obj : bald_output_dyn_entry.bald_input_types.ObjectFile (σ := σ)}
    (file : r.files.val[DynamicRows.number s.file]? = some obj) {source : bald_output_dyn_entry.bald_elf_abi.Sym}
    (symbol : obj.symbols.val[DynamicRows.number s.sym]? = some source)
    (own : bald_output_dyn_entry.bald_resolve_types.Resolution.is_defsym_alias r.resolution id = ok false)
    (inside : source.st_shndx ≠ 0xfff1#u16) (sections : ∀ n ∈ r.sec_shndx.val, n ≠ 0#u16 ∧ n ≠ 0xfff1#u16)
    (placed : ∀ n part places p size, bald_output_dyn_entry.bald_input_types.SymbolId.index s.sym = ok n →
      bald_output_dyn_entry.bald_input_types.ObjectFile.sym_real_section obj n = ok (some part) →
      r.layout.sections.placements.val[DynamicRows.number s.file]? = some places → places.val[DynamicRows.number part]? = some p →
      bald_output_dyn_entry.bald_layout_placement.Deletions.remap_size r.layout.relocations.deletions ⟨s.file,part⟩ source.st_value source.st_size = ok size →
      2 < DynamicRows.number p.out_sec ∧ o.size = size.val)
    (binding : o.binding = RowConditions.binding r.layout.dynamic.gnu_unique g.rank.val (source.st_info.val/16))
    (vis : o.visibility = g.visibility.val % 4) (fixed : o.fixed = false)
    (direct : source.st_info &&& 15#u8 ≠ 10#u8 → o.kind = source.st_info.val % 16 ∧ o.value = (DynamicRows.home r id source).val)
    (indirect : source.st_info &&& 15#u8 = 10#u8 →
      (∀ e ∈ r.by_addr.val, e.2.2 ≠ 0#u16 ∧ e.2.2 ≠ 0xfff1#u16) ∧ o.loose = true ∧
      (∀ resolver, bald_output_dyn_entry.ifunc_resolver r.layout obj s source = ok resolver →
        o.value = resolver.val ∧ o.kind = 10 ∨ o.value = (value r id).val ∧ o.value ≠ resolver.val ∧ o.kind = 2) ∧
      ∀ place sym, Records.entry r id place = ok (.Ok sym) → sym.st_value.val = o.value)
    (numbered_ : Numbered t (old.versym.val.map (·.val)) (k+1) o.tag) :
    AtSymbol r old texts t k o.name (fun i => t.offers o i = true) := by
  apply src.exported numbered_
  intro place x ran sym eq rows names numbers i seat ver
  by_cases code : source.st_info &&& 15#u8 = 10#u8
  · obtain ⟨addresses,loose,which,addr⟩ := indirect code
    exact RowConditions.indirect_offers r id place g src.plain src.resolved def_ file symbol code own inside sections addresses
      x ran sym eq o seat placed binding loose which (addr place sym (by rw [ran,eq])) fixed vis ver
  · obtain ⟨kind,addr⟩ := direct code
    exact RowConditions.defined_offers r id place g src.plain src.resolved def_ file symbol code own inside sections
      x ran sym eq o seat placed binding kind vis addr fixed ver

/-- A definition supplied by the linker, including the value chosen by a script. -/
theorem selected_linker {o : Offer} (src : Source r old texts k o.name id g)
    (def_ : g.def = .LinkerDefined)
    (binding : ∀ b, Records.linker_binding r id g = ok b → o.binding = b.val ∧ b.val < 16)
    (size : o.size = (((LinkerRows.given r id).map (·.2)).getD 0#u64).val)
    (fields : ∀ aliases resolver script, Records.resolvers r id g = ok (aliases,resolver) → Records.script r id = ok script →
      (∀ b, Records.linker_type r id g script resolver = ok b → o.kind = b.val ∧ b.val < 16) ∧
      o.value = (LinkerRows.shown r id (script.map (·.1)) resolver).val ∧
      ∀ n, Records.linker_section r id g script (resolver.getD (value r id)) (value r id) = ok n → n ≠ 0#u16 ∧
        (o.moves = true → o.kind = 6 ∨ n ≠ 0xfff1#u16) ∧ (o.fixed = true → o.kind = 6 ∨ n = 0xfff1#u16))
    (vis : o.visibility = g.visibility.val % 4)
    (numbered_ : Numbered t (old.versym.val.map (·.val)) (k+1) o.tag) :
    AtSymbol r old texts t k o.name (fun i => t.offers o i = true) := by
  apply src.exported numbered_
  intro place x ran sym eq rows names numbers i seat ver
  exact RowConditions.linker_offers r id place g src.plain src.resolved def_ x ran sym eq o seat binding size fields vis ver

#print axioms selected_common
#print axioms selected_thread
#print axioms selected_section
#print axioms selected_linker

/-- A reference that neither the objects nor a library define. -/
theorem selected_undefined {o : Asked} (src : Source r old texts k o.name id g)
    (def_ : g.def = .WeakUndef ∨ g.def = .DeferredUndef) (seen_ : g.visibility.val % 4 = 0)
    (optional : ∀ strong, Global.strong_reference g = ok strong → o.optional = strong.isNone)
    (zero : o.value = 0) (ver : t.view.versions.lookup ((version old k).getD 0) = o.version) :
    AtSymbol r old texts t k o.name (fun i => t.asks o i = true) := by
  refine ⟨(List.getElem?_eq_some_iff.mp src.global).1,src.named,?_⟩
  intro a place a_ _ x ran sym eq rows names numbers i seat at_
  have same : id = a := Option.some.inj (src.global.symm.trans a_)
  subst a
  exact RowConditions.undefined_asks r id place g src.plain src.resolved def_ seen_ x ran sym eq o seat optional zero (by rw [at_]; exact ver)

/-- A library import in a shared object. Its value is necessarily zero. -/
theorem selected_imported {o : Asked} (src : Source r old texts k o.name id g)
    {library kind size weak} (def_ : g.def = .Dynamic library kind size weak)
    (copy : DynamicRows.find r.copy_addresses id = none) (common : g.lost_copy ≠ .Unique)
    (type_ : kind.val < 16) (seen_ : g.visibility.val % 4 = 0) (shared : r.layout.dynamic.shared = true)
    (optional : o.optional = weak) (zero : o.value = 0)
    (ver : t.view.versions.lookup ((version old k).getD 0) = o.version) :
    AtSymbol r old texts t k o.name (fun i => t.asks o i = true) := by
  refine ⟨(List.getElem?_eq_some_iff.mp src.global).1,src.named,?_⟩
  intro a place a_ _ x ran sym eq rows names numbers i seat at_
  have same : id = a := Option.some.inj (src.global.symm.trans a_)
  subst a
  refine RowConditions.imported_asks r id place g src.plain src.resolved def_ copy common type_ seen_ x ran sym eq o seat optional ?_
    (by rw [at_]; exact ver) (fun h => absurd zero h)
  obtain ⟨-,-,-,-,value,-⟩ := DynamicRows.imported r id place g src.plain src.resolved def_ copy common type_ x ran sym eq
  rcases value with is | ⟨no,-⟩
  · rw [zero,is]; rfl
  · simp [shared] at no

/-- A copied variable with the output address and the library version chosen for this global. -/
theorem selected_copied {o : Copied} (src : Source r old texts k o.name id g)
    {library kind size weak} (def_ : g.def = .Dynamic library kind size weak)
    {addr shndx own} (copy : DynamicRows.find r.copy_addresses id = some (addr,shndx,own))
    (real : shndx ≠ 0#u16) (common : g.lost_copy ≠ .Unique) (known : kind.val ∈ [0,1,2,5])
    (seen_ : g.visibility.val % 4 ∈ [0,3]) (kind_ : o.kind = kind.val) (size_ : o.size = size.val) (value : o.value = addr.val)
    (ver : t.view.versions.lookup ((version old k).getD 0) = o.version)
    (foreign_ : tag t.view.own ((version old k).getD 0) = none)
    (plain : o.version = none → version old k = none ∨ version old k = some 1)
    (shown : ∀ n, version old k = some n → o.hidden = true ∨ n < 0x8000) :
    AtSymbol r old texts t k o.name (fun i => t.copies o i = true) := by
  refine ⟨(List.getElem?_eq_some_iff.mp src.global).1,src.named,?_⟩
  intro a place a_ _ x ran sym eq rows names numbers i seat at_
  have same : id = a := Option.some.inj (src.global.symm.trans a_)
  subst a
  refine RowConditions.copied_holds r id place g src.plain src.resolved def_ copy real common known seen_ x ran sym eq o seat kind_ size_ value
    (by rw [at_]; exact ver) (by rw [at_]; exact foreign_) (fun no => ?_) (fun n h => shown n (at_.symm.trans h))
  rcases plain no with h | h
  · exact .inl (no_numbers seat (at_.trans h))
  · exact .inr (at_.trans h)

#print axioms selected_fixed
#print axioms selected_undefined
#print axioms selected_imported
#print axioms selected_copied

#print axioms from_run
#print axioms at_symbol
#print axioms selected
end SeatedRows
