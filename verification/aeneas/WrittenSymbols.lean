import SeatedSymbols
import SymbolTableRuns

/-! From the order that layout gives the dynamic symbols to the rows that the writer stores: every symbol, and every other name of a copied
variable, has one row, made from its own name, and the version number at this row is its own. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open bald_layout_dyn_gnu_order.bald_input_types (GlobalId DynamicSymbolId)
open bald_layout_dyn_gnu_order.bald_layout_types (DynStringOffset)
open bald_output_dyn_symbols (fill_runs MakeRows)
open ExportRows (symbol)
open ExportTable (Ordered)
open SeatedSymbols (Seated count)
namespace WrittenSymbols

abbrev Sym := bald_output_dyn_symbols.bald_elf_abi.Sym
/-- The two crates have their own translation of these types. -/
abbrev Tables := bald_layout_dyn_gnu_order.DynsymTables
abbrev Alias := bald_layout_dyn_gnu_order.bald_layout_types.CopyAlias
abbrev Written := bald_output_dyn_symbols.bald_layout_types.CopyAlias

/-- The writer reads what layout wrote. -/
structure Same (b : Written) (a : Alias) : Prop where
  name_ : b.«name» = a.«name»
  copy : b.copy = a.copy
  index : b.index = a.index
  sym_type : b.sym_type = a.sym_type
  weak : b.weak = a.weak
  copy_record : b.copy_record = a.copy_record
  size : b.size = a.size

variable {M S : Type} (inst : MakeRows M S)

/-- The writer makes the row of an ordinary symbol from the symbol and the name at its position. -/
def Reads (t : Tables) (f : M) (Makes : GlobalId → DynStringOffset → Sym → Prop) : Prop := ∀ (position index : Std.Usize) o o' s,
  inst.ordinary f position index o = ok (.Ok s,o') → ∃ g place, t.dynsyms.val[position.val]? = some g ∧ t.name_offsets.val[position.val]? = some place ∧ Makes g place s

variable {old new : Tables} {sysv : Bool} {first : Nat} {e : Nat → Nat}

/-- Row `n` is that of symbol `k` of the old order. -/
def Of (old new : Tables) (Makes : GlobalId → DynStringOffset → Sym → Prop) (k n : Nat) (s : Sym) : Prop :=
  ∃ g place, old.dynsyms.val[k]? = some g ∧ old.name_offsets.val[k]? = some place ∧ Makes g place s ∧ Seated new n g place old.versym.val[k+1]?

/-- Row `n` is that of the other name `k`. -/
def Copy (old : Tables) (f : M) (k n : Nat) (s : Sym) : Prop :=
  ∃ a b i, old.aliases.val[k]? = some a ∧ Same b { a with index := i } ∧ symbol i = n ∧ inst.of_alias f b = ok (.Ok s)

theorem same_rows {l : List Written} {l' : List Alias} (same : List.Forall₂ Same l l') : l.map SymbolPlaces.row = l'.map (symbol ·.index) := by
  induction same with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons,List.map_cons,ih]
    congr 1
    show UScalar.val (ty := .U32) _ = UScalar.val (ty := .U32) _
    rw [h.index]

theorem same_before {l : List Written} {l' : List Alias} (same : List.Forall₂ Same l l') (n : Nat) : SymbolPlaces.before l n = ExportTable.before l' n := by
  have one : SymbolPlaces.before l n = (l.map SymbolPlaces.row).countP (· < n) := by rw [List.countP_map]; rfl
  have two : ExportTable.before l' n = (l'.map (symbol ·.index)).countP (· < n) := by rw [List.countP_map]; rfl
  rw [one,two,same_rows same]

theorem same_of {l : List Written} {l' : List Alias} (same : List.Forall₂ Same l l') : ∀ a ∈ l', ∃ b ∈ l, Same b a := by
  induction same with
  | nil => simp
  | cons h _ ih =>
    intro a mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨b,m,s⟩ := ih a mem; exact ⟨b,List.mem_cons_of_mem _ m,s⟩

/-- What row `n` has for the symbol that is number `k` of the old order, where the other names of copied variables come last. -/
structure Holds (old new : Tables) (f : M) (Makes : GlobalId → DynStringOffset → Sym → Prop) (k n : Nat) (s : Sym) : Prop where
  usual : k < old.dynsyms.val.length → Of old new Makes k n s
  other : old.dynsyms.val.length ≤ k → Copy inst old f (k-old.dynsyms.val.length) n s
  version : new.versym.val[n]? = old.versym.val[k+1]?

/-- The old order has each number once. -/
theorem once (h : Ordered old new sysv first e) {p q : Nat} (p_ : p < count old) (q_ : q < count old) (same : e p = e q) : p = q := by
  have nodup : ((List.range (count old)).map e).Nodup := h.perm.nodup_iff.2 List.nodup_range
  have := (List.nodup_iff_injective_getElem.1 nodup) (a₁ := ⟨p,by simpa using p_⟩) (a₂ := ⟨q,by simpa using q_⟩) (by simpa using same)
  simpa using this

/-- The layout of the symbols and the writer together. Each symbol has a row of its own, and each row a symbol. Row 0 of the file is the
empty one, so row `n` is at `n-1` of these. -/
theorem written (h : Ordered old new sysv first e) (offsets : old.name_offsets.val.length = old.dynsyms.val.length)
    (Makes : GlobalId → DynStringOffset → Sym → Prop) (par : bald_par.Par) (rows : Slice Sym) (aliases : Slice Written) (f : M)
    (runs : Slice (core.result.Result (alloc.vec.Vec S) bald_output_dyn_symbols.anyhow.Error)) (same : List.Forall₂ Same aliases.val new.aliases.val)
    (reads : Reads inst new f Makes) (size : rows.val.length = count new) (small : count new < Std.Usize.max) (many : runs.val.length = (rows.val.length+4095)/4096) :
    Gives (fill_runs inst par rows aliases f runs) fun r => (∀ x ∈ r.2.val, ∃ slots, x = .Ok slots) → r.1.val.length = count old ∧
      ∃ row : Nat → Nat, (∀ n, 0 < n → n ≤ count old → ∃ k < count old, row k = n) ∧
        ∀ k < count old, 0 < row k ∧ row k ≤ count old ∧ ∃ s, r.1.val[row k-1]? = some s ∧ Holds inst old new f Makes k (row k) s := by
  have up : SymbolPlaces.Ascending aliases.val := by
    refine ⟨by rw [same_rows same]; exact h.rising,fun b mem => ?_⟩
    have : SymbolPlaces.row b ∈ new.aliases.val.map (symbol ·.index) := by rw [← same_rows same]; exact List.mem_map.2 ⟨b,mem,rfl⟩
    obtain ⟨a,mem,is⟩ := List.mem_map.1 this
    have := (h.within a mem).1
    omega
  refine Gives.imp (SymbolTableRuns.table_filled inst par rows aliases f runs up (by omega) many) fun r filled fine => ?_
  obtain ⟨-,filled⟩ := filled
  obtain ⟨long,each_⟩ := filled fine
  rw [size,SeatedSymbols.as_many h] at long
  refine ⟨long,?_⟩
  choose! at_ inside is using fun k (lt : k < count old) => SeatedSymbols.reached h lt
  refine ⟨fun k => at_ k+1,fun n pos le => ?_,fun k lt => ⟨Nat.succ_pos _,inside k lt,?_⟩⟩
  · have lt : e (n-1) < count old := List.mem_range.1 (h.perm.subset (List.mem_map.2 ⟨n-1,List.mem_range.2 (show n-1 < count old by omega),rfl⟩))
    have := once h (inside _ lt) (show n-1 < count old by omega) (is _ lt)
    exact ⟨_,lt,by dsimp only; omega⟩
  suffices all_ : ∀ q < count old, e q = k → ∃ s, r.1.val[q]? = some s ∧ Holds inst old new f Makes k (q+1) s from all_ _ (inside k lt) (is k lt)
  intro q q_ here
  have at_s := List.getElem?_eq_getElem (show q < r.1.val.length by omega)
  refine ⟨_,at_s,?_⟩
  generalize r.1.val[q]'(by omega) = s at at_s ⊢
  have version := h.version q q_
  rw [here] at version
  refine ⟨fun low => ?_,fun high => ?_,version⟩
  · have g_ : old.dynsyms.val[e q]? = some old.dynsyms.val[k] := by rw [here]; exact List.getElem?_eq_getElem low
    have place_ : old.name_offsets.val[e q]? = some (old.name_offsets.val[k]'(by omega)) := by rw [here]; exact List.getElem?_eq_getElem (by omega)
    have seat := SeatedSymbols.seat_of h q_ g_ place_
    rw [here] at g_ place_ seat
    have none_ : ∀ b ∈ aliases.val, SymbolPlaces.row b ≠ 1+q := by
      intro b mem is
      have : SymbolPlaces.row b ∈ new.aliases.val.map (symbol ·.index) := by rw [← same_rows same]; exact List.mem_map.2 ⟨b,mem,rfl⟩
      obtain ⟨a,mem,eq⟩ := List.mem_map.1 this
      exact seat.own a mem (by omega)
    obtain ⟨position,index,o,o',called,position_,-⟩ := (each_ q s at_s).usual none_
    obtain ⟨g',place',one,two,makes⟩ := reads _ _ _ _ _ called
    rw [position_,same_before same,Nat.add_comm 1 q] at one two
    rw [seat.symbol_,Option.some.injEq] at one
    rw [seat.name_,Option.some.injEq] at two
    subst one two
    exact ⟨_,_,g_,place_,makes,seat⟩
  · obtain ⟨a,i,a_,i_,mem⟩ := h.copy q q_ (by omega)
    rw [here] at a_
    obtain ⟨b,mem,is⟩ := same_of same _ mem
    refine ⟨a,b,i,a_,is,i_,(each_ q s at_s).copy b mem ?_⟩
    have : SymbolPlaces.row b = symbol i := by
      show UScalar.val (ty := .U32) _ = UScalar.val (ty := .U32) _
      rw [is.index]
    omega

#print axioms written
end WrittenSymbols
