import CopiedRows
import IndirectRows
import LinkerRows
import SystemLinkSymbolRows

/-! Bald's rows of the dynamic symbols say what `TablesClaim` asks for: "requests", "copied variables" and "exports", each for one symbol. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open bald_output_dyn_entry
open bald_input_types (GlobalId)
open bald_resolve_types (Global)
open bald_layout_types (DynStringOffset CopyAlias DynamicMetadata)
open bald_elf_abi (Sym)
open DynamicRows (Plain find number value)
open CopiedRows (bound)
open SystemLink.Stages (LoadedTables Offer Copied Asked)
open SystemLink.SymbolRows (Row Stored Numbered tag asks_right copies_right offers_right visible_right)
namespace RowConditions
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The row in the file. -/
def stored (s : Sym) : Row := ⟨UScalar.val (ty := .U32) s.st_name,s.st_info.val,s.st_other.val,s.st_shndx.val,s.st_value.val,s.st_size.val⟩

theorem small (s : Sym) : (stored s).Small := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change UScalar.val (ty := .U32) s.st_name < _; scalar_tac
  · change s.st_info.val < _; scalar_tac
  · change s.st_other.val < _; scalar_tac
  · change s.st_shndx.val < _; scalar_tac
  · change s.st_value.val < _; scalar_tac
  · change s.st_size.val < _; scalar_tac

theorem bound_val (weak : Bool) (kind : Std.U8) (low : kind.val < 16) : (bound weak ||| kind).val = 16 * (if weak then 2 else 1) + kind.val := by
  have : ∀ (w : Bool) (k : Fin 16), ((if w then 32 else 16) ||| k.val) = 16 * (if w then 2 else 1) + k.val := by decide
  rw [UScalar.val_or]
  have b : (bound weak).val = if weak then 32 else 16 := by cases weak <;> rfl
  rw [b]
  exact this weak ⟨kind.val,low⟩

/-- A loader finds a copied variable. -/
theorem copy_binding (weak : Bool) (kind : Std.U8) (known : kind.val ∈ [0,1,2,5]) : (bound weak ||| kind).val/16 ∈ [1,2,10] ∧ (bound weak ||| kind).val%16 ∈ [0,1,2,5] := by
  have low : kind.val < 16 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known; omega
  rw [bound_val _ _ low]
  have b : (16 * (if weak then 2 else 1) + kind.val)/16 = if weak then 2 else 1 := by cases weak <;> simp <;> omega
  have k : (16 * (if weak then 2 else 1) + kind.val)%16 = kind.val := by omega
  rw [b,k]
  exact ⟨by cases weak <;> decide,known⟩

theorem named {names : Nat → Option (List Nat)} {n : Nat} {text : List Nat} (h : names n = some text) : (names n).isSome := by rw [h]; rfl

/-- Where a symbol is in the file: its row, its name in the strings, and its version number. -/
structure Seat (t : LoadedTables) (rows : List Row) (names : Nat → Option (List Nat)) (numbers : List Nat) (i : Nat) (sym : Sym) (text : List Nat) : Prop where
  tables : Stored t rows names numbers
  row : rows[i]? = some (stored sym)
  name_ : names (UScalar.val (ty := .U32) sym.st_name) = some text
  each : ∀ n ∈ numbers, n < 2^16
  /-- The first row is empty. -/
  later : i ≠ 0

/-- No mark on the version number hides the symbol from a loader, unless all who ask for it name the version. -/
def Shown (numbers : List Nat) (i : Nat) (hidden : Bool) : Prop := ∀ n, numbers[i]? = some n → hidden = true ∨ n < 0x8000

variable {t : LoadedTables} {rows : List Row} {names : Nat → Option (List Nat)} {numbers : List Nat} {i : Nat}

/-- A symbol that a library defines, without a copy. -/
theorem imported_asks (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {library kind size weak} (def_ : g.def = .Dynamic library kind size weak)
    (copy : find r.copy_addresses gidx = none) (common : g.lost_copy ≠ .Unique) (type_ : kind.val < 16) (seen : g.visibility.val % 4 = 0) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Asked, Seat t rows names numbers i sym o.name → o.optional = weak →
      o.value = sym.st_value.val → t.view.versions.lookup (numbers[i]?.getD 0) = o.version →
      -- A function with its address in this file has to be found here.
      (o.value ≠ 0 → kind.val ∈ [0,1,2,5,10] ∧ Shown numbers i o.hidden) → t.asks o i = true := by
  refine Gives.imp (DynamicRows.imported r gidx off g plain at_ def_ copy common type_) fun s made sym eq o seat optional value version found => ?_
  obtain ⟨-,place,-,other,-,info⟩ := made sym eq
  have other_ : (stored sym).other % 4 = 0 := by change sym.st_other.val % 4 = 0; rw [other]; exact seen
  refine asks_right seat.tables seat.row (small sym) seat.each seat.later seat.name_ ?_ value.symm (by change sym.st_shndx.val = 0; rw [place]; rfl) version ?_ other_ ?_
  all_goals have low_ : (if kind = 10#u8 then 2 else kind.val) < 16 := by split <;> omega
  · change sym.st_info.val/16 = 2 ↔ _
    rw [info,optional]
    cases weak <;> simp <;> omega
  · change sym.st_info.val/16 = 1 ∨ sym.st_info.val/16 = 2
    rw [info]
    cases weak <;> simp <;> omega
  · by_cases zero : o.value = 0
    · exact .inl zero
    obtain ⟨known,shown⟩ := found zero
    refine .inr (visible_right seat.tables seat.row (small sym) seat.each (by
      change (names (UScalar.val (ty := .U32) sym.st_name)).isSome = true
      rw [seat.name_]; rfl) ?_ (by rw [other_]; decide) ?_ shown)
    · change sym.st_info.val/16 ∈ _
      have : sym.st_info.val/16 = 1 ∨ sym.st_info.val/16 = 2 := by rw [info]; cases weak <;> simp <;> omega
      rcases this with h | h <;> rw [h] <;> decide
    · change sym.st_info.val%16 ∈ _
      have : sym.st_info.val%16 = if kind = 10#u8 then 2 else kind.val := by omega
      rw [this]
      split
      · decide
      · rename_i no
        have : kind.val ≠ 10 := fun h => no (UScalar.eq_of_val_eq h)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at known ⊢
        omega

/-- A symbol that nothing defines. -/
theorem undefined_asks (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) (def_ : g.def = .WeakUndef ∨ g.def = .DeferredUndef) (seen : g.visibility.val % 4 = 0) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Asked, Seat t rows names numbers i sym o.name →
      (∀ strong, Global.strong_reference g = ok strong → o.optional = strong.isNone) → o.value = 0 →
      t.view.versions.lookup (numbers[i]?.getD 0) = o.version → t.asks o i = true := by
  refine Gives.imp (CopiedRows.undefined r gidx off g plain at_ def_) fun s made sym eq o seat optional value version => ?_
  obtain ⟨strong,strong_,rfl⟩ := made sym eq
  have low : (if g.undef_type &&& 15#u8 = 10#u8 then 2#u8 else g.undef_type &&& 15#u8).val < 16 := by
    split
    · decide
    · rw [UScalar.val_and]; exact Nat.lt_succ_of_le Nat.and_le_right
  refine asks_right seat.tables seat.row (small _) seat.each seat.later seat.name_ ?_ (by rw [value]; rfl) rfl version ?_ seen (.inl value)
  · change (bound strong.isNone ||| _).val/16 = 2 ↔ _
    rw [bound_val _ _ low,optional strong strong_]
    cases strong.isNone <;> simp <;> omega
  · change (bound strong.isNone ||| _).val/16 = 1 ∨ (bound strong.isNone ||| _).val/16 = 2
    rw [bound_val _ _ low]
    cases strong.isNone <;> simp <;> omega

/-- A variable of a library that the loader copies into the file. -/
theorem copied_holds (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {library kind size weak} (def_ : g.def = .Dynamic library kind size weak)
    {place index own} (copy : find r.copy_addresses gidx = some (place,index,own)) (real : index ≠ 0#u16) (common : g.lost_copy ≠ .Unique) (known : kind.val ∈ [0,1,2,5])
    (seen : g.visibility.val % 4 ∈ [0,3]) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Copied, Seat t rows names numbers i sym o.name → o.kind = kind.val → o.size = size.val →
      o.value = place.val → t.view.versions.lookup (numbers[i]?.getD 0) = o.version → tag t.view.own (numbers[i]?.getD 0) = none →
      (o.version = none → numbers = [] ∨ numbers[i]? = some 1) → Shown numbers i o.hidden → t.copies o i = true := by
  refine Gives.imp (CopiedRows.copied r gidx off g plain at_ def_ copy real common) fun s made sym eq o seat kind_ size_ value version own plain_ shown => ?_
  obtain rfl := made sym eq
  refine copies_right seat.tables seat.row (small _) seat.each seat.later seat.name_ ?_ size_.symm value.symm
    (fun h => real (UScalar.eq_of_val_eq h)) version own plain_
    (visible_right seat.tables seat.row (small _) seat.each (named seat.name_) (copy_binding _ _ known).1 seen (copy_binding _ _ known).2 shown)
  change (bound _ ||| kind).val % 16 = _
  have low : kind.val < 16 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at known; omega
  rw [bound_val _ _ low,kind_]; omega

/-- Another name for a copied variable. -/
theorem aliased_holds (a : CopyAlias) (dynamic : DynamicMetadata) (copies : std.collections.hash.map.HashMap GlobalId (Std.U64 × Std.U16 × Bool)) (known : a.sym_type.val ∈ [0,1,2,5])
    (real : ∀ copy at_ index weak, find copies copy = some (at_,index,weak) → index ≠ 0#u16) :
    Gives (alias_symbol a dynamic copies) fun s => ∀ sym, s = .Ok sym → ∀ o : Copied, Seat t rows names numbers i sym o.name → o.kind = a.sym_type.val →
      o.size = a.size.val →
      (∀ copy at_ index weak, dynamic.copies.val[(show Std.U32 from a.copy).val]? = some copy → find copies copy.global = some (at_,index,weak) → o.value = at_.val) →
      t.view.versions.lookup (numbers[i]?.getD 0) = o.version → tag t.view.own (numbers[i]?.getD 0) = none →
      (o.version = none → numbers = [] ∨ numbers[i]? = some 1) → Shown numbers i o.hidden → t.copies o i = true := by
  refine Gives.imp (CopiedRows.aliased a dynamic copies) fun s made sym eq o seat kind_ size_ value version own plain_ shown => ?_
  obtain ⟨copy,at_,index,weak,copy_,found,rfl⟩ := made sym eq
  refine copies_right seat.tables seat.row (small _) seat.each seat.later seat.name_ ?_ size_.symm (value _ _ _ _ copy_ found).symm
    (fun h => real _ _ _ _ found (UScalar.eq_of_val_eq h)) version own plain_
    (visible_right seat.tables seat.row (small _) seat.each (named seat.name_) (copy_binding _ _ known).1 (show 0 % 4 ∈ [0,3] by decide) (copy_binding _ _ known).2 shown)
  change (bound _ ||| a.sym_type).val % 16 = _
  have low : a.sym_type.val < 16 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at known; omega
  rw [bound_val _ _ low,kind_]; omega

/-- A symbol with a fixed value. -/
theorem fixed_offers (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {v size kind b} (def_ : g.def = .Absolute v size kind b) (type_ : kind.val < 16) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Offer, Seat t rows names numbers i sym o.name → o.binding = 1 → o.kind = kind.val →
      o.visibility = g.visibility.val % 4 → o.size = size.val → o.value = v.val → o.moves = false → Numbered t numbers i o.tag → t.offers o i = true := by
  refine Gives.imp (CopiedRows.fixed r gidx off g plain at_ def_) fun s made sym eq o seat binding kind_ seen size_ value moves numbered => ?_
  obtain rfl := made sym eq
  refine offers_right seat.tables seat.row (small _) seat.each seat.later seat.name_ (by rw [kind_]; exact type_) ?_ seen.symm (.inl size_.symm) value.symm
    (show (0xfff1#u16 : Std.U16).val ≠ 0 by decide) (fun h => by rw [moves] at h; cases h) (fun _ => .inr rfl) numbered
  change (bound false ||| kind).val = _
  rw [bound_val _ _ type_,kind_,binding]; rfl

/-- The binding of a definition: a unique symbol is an ordinary one unless the option for it is on, and a weak or strong definition can make the global so. -/
def binding (unique : Bool) (rank b : Nat) : Nat :=
  let plain := if b = 10 ∧ unique = false then 1 else b
  if rank = 1 ∧ plain = 1 then 2 else if rank = 3 ∧ plain = 2 then 1 else plain

theorem high (x : Std.U8) : ∃ y, x >>> 4#i32 = ok y ∧ Std.U8.wrapping_shr x (IScalar.hcast .U32 4#i32) = y ∧ y.val = x.val / 16 := by
  refine ⟨⟨x.bv >>> 4⟩,by rw [Straight.shr x 4#i32 (by decide)]; rfl,?_,?_⟩
  · apply UScalar.eq_of_val_eq
    rfl
  · change (x.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem low (x : Std.U8) : (x &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 4

theorem joined (b x : Std.U8) (high_ : b.val % 16 = 0) : (b ||| (x &&& 15#u8)).val = b.val + x.val % 16 := by
  rw [UScalar.val_or,low]
  have : ∀ (b : Fin 16) (k : Fin 16), (16 * b.val ||| k.val) = 16 * b.val + k.val := by decide
  have lt : b.val < 256 := by scalar_tac
  have := this ⟨b.val/16,by omega⟩ ⟨x.val%16,by omega⟩
  dsimp only at this
  rwa [show 16 * (b.val/16) = b.val by omega] at this

theorem unique_right (x : Std.U8) (unique : Bool) : Gives (bald_elf_types.plain_binding x unique) fun out =>
    out.val = 16 * (if x.val/16 = 10 ∧ unique = false then 1 else x.val/16) + x.val % 16 := by
  obtain ⟨y,checked,wrapped,y_⟩ := high x
  have ten : bald_elf_types.STB_GNU_UNIQUE = 10#u8 := by simp only [global_simps]
  have one : bald_elf_types.STB_GLOBAL = 1#u8 := by simp only [global_simps]
  unfold bald_elf_types.plain_binding
  cases unique with
  | true => exact Gives.ret (by simp; omega)
  | false =>
    simp only [Bool.false_eq_true,ite_false,checked,wrapped,ten,one,lift,bind_ok,bind_tc_ok,DynamicRows.high1,DynamicRows.high1']
    by_cases h : y = 10#u8
    · rw [ite_eq_left h]
      have : x.val/16 = 10 := by rw [← y_,h]; rfl
      exact Gives.ret (by rw [joined _ _ (by decide),ite_eq_left ⟨this,by simp⟩]; rfl)
    · rw [ite_eq_right h]
      have : ¬x.val/16 = 10 := fun e => h (UScalar.eq_of_val_eq (y_.trans e))
      exact Gives.ret (by rw [ite_eq_right (fun e => this e.1)]; omega)

theorem rank_right (g : Global (σ := σ)) (x : Std.U8) : Gives (Global.defined_info g x) fun out =>
    out.val = 16 * (if g.rank.val = 1 ∧ x.val/16 = 1 then 2 else if g.rank.val = 3 ∧ x.val/16 = 2 then 1 else x.val/16) + x.val % 16 := by
  obtain ⟨y,checked,wrapped,y_⟩ := high x
  have one : bald_elf_types.STB_GLOBAL = 1#u8 := by simp only [global_simps]
  have two : bald_elf_types.STB_WEAK = 2#u8 := by simp only [global_simps]
  unfold Global.defined_info
  simp only [checked,wrapped,one,two,lift,bind_ok,bind_tc_ok,DynamicRows.high1,DynamicRows.high1',DynamicRows.high2,DynamicRows.high2']
  split
  · rename_i rank_
    split
    · rename_i y1
      exact Gives.ret (by rw [joined _ _ (by decide),ite_eq_left ⟨by rw [rank_]; rfl,by rw [← y_]; rfl⟩]; rfl)
    · rename_i no
      exact Gives.ret (by rw [rank_,ite_eq_right (fun e => no (UScalar.eq_of_val_eq (y_.trans e.2))),ite_eq_right (fun e => absurd e.1 (by decide))]; omega)
  · rename_i rank_
    split
    · exact Gives.ret (by rw [joined _ _ (by decide),rank_,← y_]; rfl)
    · rename_i no
      exact Gives.ret (by rw [rank_,ite_eq_right (fun e => absurd e.1 (by decide)),ite_eq_right (fun e => no (UScalar.eq_of_val_eq (y_.trans e.2)))]; omega)
  · rename_i n1 n3
    exact Gives.ret (by rw [ite_eq_right (fun e => n1 (UScalar.eq_of_val_eq e.1)),ite_eq_right (fun e => n3 (UScalar.eq_of_val_eq e.1))]; omega)

theorem info_right (g : Global (σ := σ)) (x : Std.U8) (unique : Bool) : Gives (bald_elf_types.plain_binding x unique >>= Global.defined_info g) fun out =>
    out.val = 16 * binding unique g.rank.val (x.val/16) + x.val % 16 := by
  refine Gives.step fun info one => Gives.imp (rank_right g info) fun out is => ?_
  have info_ := unique_right x unique info one
  dsimp only at info_
  have h : info.val/16 = if x.val/16 = 10 ∧ unique = false then 1 else x.val/16 := by omega
  have l : info.val%16 = x.val%16 := by omega
  rw [is,h,l]; rfl

/-- A common symbol that is no thread-local one. -/
theorem common_offers (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {size align} (def_ : g.def = .Common size align) (ordinary : g.tls &&& bald_resolve_types.TLS_COMMON = 0#u8)
    (real : r.common_shndx ≠ 0#u16) (moves : r.common_shndx ≠ 0xfff1#u16) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Offer, Seat t rows names numbers i sym o.name → o.binding = 1 →
      (∀ kind, Global.common_type g r.dynamic.lld = ok kind → o.kind = kind.val ∧ kind.val < 16) →
      o.visibility = g.visibility.val % 4 → o.size = size.val → o.value = (value r gidx).val → o.fixed = false → Numbered t numbers i o.tag → t.offers o i = true := by
  refine Gives.imp (CopiedRows.common r gidx off g plain at_ def_) fun s made sym eq o seat binding kinds seen size_ value fixed numbered => ?_
  obtain ⟨kind,index,kind_,made,-⟩ := made sym eq
  obtain rfl := made ordinary
  obtain ⟨kind_,type_⟩ := kinds kind kind_
  refine offers_right seat.tables seat.row (small _) seat.each seat.later seat.name_ (by rw [kind_]; exact type_) ?_ seen.symm (.inl size_.symm) value.symm
    (fun h => real (UScalar.eq_of_val_eq h)) (fun _ => .inr fun h => moves (UScalar.eq_of_val_eq h)) (fun h => by rw [fixed] at h; cases h) numbered
  change (bound false ||| kind).val = _
  rw [bound_val _ _ type_,kind_,binding]; rfl

/-- A thread-local common symbol. Its address lies in a thread-local section of the output. -/
theorem thread_common_offers (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {size align} (def_ : g.def = .Common size align) (thread : g.tls &&& bald_resolve_types.TLS_COMMON ≠ 0#u8)
    (sections : ∀ n ∈ r.sec_shndx.val, n ≠ 0#u16) (inside : ∃ s ∈ r.layout.sections.outsecs.val, CopiedRows.Holds s (value r gidx)) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Offer, Seat t rows names numbers i sym o.name → o.binding = 1 → o.kind = 6 →
      o.visibility = g.visibility.val % 4 → o.size = size.val →
      o.value = (core.num.U64.wrapping_sub (value r gidx) ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64)).val → Numbered t numbers i o.tag → t.offers o i = true := by
  refine Gives.imp (CopiedRows.common r gidx off g plain at_ def_) fun s made sym eq o seat binding kind seen size_ value numbered => ?_
  obtain ⟨k,index,k_,-,made⟩ := made sym eq
  obtain ⟨rfl,place⟩ := made thread
  have six : k = 6#u8 := by
    have tls : bald_elf_types.STT_TLS = 6#u8 := by simp only [global_simps]
    unfold Global.common_type at k_
    have yes : (g.tls &&& bald_resolve_types.TLS_COMMON != 0#u8) = true := by simpa using thread
    simp only [lift,bind_ok,bind_tc_ok,yes,ite_true,tls,ok.injEq] at k_
    exact k_.symm
  subst six
  refine offers_right seat.tables seat.row (small _) seat.each seat.later seat.name_ (by omega) ?_ seen.symm (.inl size_.symm) value.symm
    (fun h => sections _ (place inside) (UScalar.eq_of_val_eq h)) (fun _ => .inl kind) (fun _ => .inl kind) numbered
  change (bound false ||| 6#u8).val = _
  rw [bound_val _ _ (by decide),kind,binding]; rfl

/-- A symbol that an object of the link defines in a section of the output. It is no indirect function. -/
theorem defined_offers (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {s : bald_input_types.InputSymbolId} (def_ : g.def = .Section s) {obj : bald_input_types.ObjectFile}
    (file : r.files.val[number s.file]? = some obj) {source : Sym} (symbol : obj.symbols.val[number s.sym]? = some source)
    (code : source.st_info &&& 15#u8 ≠ 10#u8) (own : bald_resolve_types.Resolution.is_defsym_alias r.resolution gidx = ok false)
    (inside : source.st_shndx ≠ 0xfff1#u16) (sections : ∀ n ∈ r.sec_shndx.val, n ≠ 0#u16 ∧ n ≠ 0xfff1#u16) :
    Gives (Records.entry r gidx off) fun x => ∀ sym, x = .Ok sym → ∀ o : Offer, Seat t rows names numbers i sym o.name →
      -- Its section is in the output, and relaxation leaves this much of the symbol.
      (∀ n part places p size, bald_input_types.SymbolId.index s.sym = ok n → bald_input_types.ObjectFile.sym_real_section obj n = ok (some part) →
        r.layout.sections.placements.val[number s.file]? = some places → places.val[number part]? = some p →
        bald_layout_placement.Deletions.remap_size r.layout.relocations.deletions ⟨s.file,part⟩ source.st_value source.st_size = ok size →
        2 < number p.out_sec ∧ o.size = size.val) →
      o.binding = binding r.layout.dynamic.gnu_unique g.rank.val (source.st_info.val/16) → o.kind = source.st_info.val % 16 →
      o.visibility = g.visibility.val % 4 → o.value = (DynamicRows.home r gidx source).val → o.fixed = false → Numbered t numbers i o.tag → t.offers o i = true := by
  refine Gives.imp (DynamicRows.defined r gidx off g plain at_ def_ file symbol code own) fun x made sym eq o seat where_ binding_ kind_ seen value_ fixed numbered => ?_
  obtain ⟨-,other,home_,placed,info,one,two⟩ := made sym eq
  obtain ⟨n,part,places,p,a,b,c,d,index,size⟩ := placed.inside inside
  obtain ⟨real,size_⟩ := where_ n part places p _ a b c d size
  obtain ⟨some_,moves⟩ := sections _ (List.mem_of_getElem? (index real))
  have info_ := info_right g source.st_info r.layout.dynamic.gnu_unique sym.st_info (by rw [one]; simpa using two)
  refine offers_right seat.tables seat.row (small sym) seat.each seat.later seat.name_ (by omega) ?_ (by rw [seen,← other]; rfl) (.inl size_.symm) (by rw [value_,← home_]; rfl)
    (fun h => some_ (UScalar.eq_of_val_eq h)) (fun _ => .inr fun h => moves (UScalar.eq_of_val_eq h)) (fun h => by rw [fixed] at h; cases h) numbered
  change sym.st_info.val = _
  rw [info_,binding_,kind_]

/-- A symbol of the linker, or one that a script assigns. `LinkerRows.type_is` and `binding_is` say which kind and binding it has, and `LinkerRows.kept` that it has a section. -/
theorem linker_offers (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) (def_ : g.def = .LinkerDefined) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → ∀ o : Offer, Seat t rows names numbers i sym o.name →
      (∀ b, Records.linker_binding r gidx g = ok b → o.binding = b.val ∧ b.val < 16) → o.size = (((LinkerRows.given r gidx).map (·.2)).getD 0#u64).val →
      (∀ aliases resolver script, Records.resolvers r gidx g = ok (aliases,resolver) → Records.script r gidx = ok script →
        (∀ k, Records.linker_type r gidx g script resolver = ok k → o.kind = k.val ∧ k.val < 16) ∧
        o.value = (LinkerRows.shown r gidx (script.map (·.1)) resolver).val ∧
        ∀ n, Records.linker_section r gidx g script (resolver.getD (value r gidx)) (value r gidx) = ok n → n ≠ 0#u16 ∧ (o.moves = true → o.kind = 6 ∨ n ≠ 0xfff1#u16) ∧
          (o.fixed = true → o.kind = 6 ∨ n = 0xfff1#u16)) →
      o.visibility = g.visibility.val % 4 → Numbered t numbers i o.tag → t.offers o i = true := by
  intro x ran sym eq o seat bindings size_ rest seen numbered
  obtain ⟨aliases,resolver,script,asked,script_,-,other,value_,place⟩ := LinkerRows.linked r gidx off g plain at_ def_ x ran sym eq
  obtain ⟨aliases',resolver',script',b,k,asked',script_',b_,k_,info,none_⟩ := LinkerRows.informed r gidx off g plain at_ def_ x ran sym eq
  obtain ⟨-,rfl⟩ : aliases = aliases' ∧ resolver = resolver' := by simpa using asked.symm.trans asked'
  obtain rfl : script = script' := by simpa using script_.symm.trans script_'
  obtain ⟨kinds,value',places⟩ := rest aliases resolver script asked script_
  obtain ⟨kind_,low_⟩ := kinds k k_
  obtain ⟨binding_,high_⟩ := bindings b b_
  obtain ⟨some_,moves,fixed⟩ := places _ place
  refine offers_right seat.tables seat.row (small sym) seat.each seat.later seat.name_ (by omega) ?_ (by rw [seen,← other]; rfl)
    (.inl (by rw [size_]; exact congrArg UScalar.val none_)) (by rw [value',← value_]; rfl)
    (fun h => some_ (UScalar.eq_of_val_eq h)) (fun m => (moves m).imp_right fun ne h => ne (UScalar.eq_of_val_eq h))
    (fun f => (fixed f).imp_right fun h => by change sym.st_shndx.val = 0xfff1; rw [h]; rfl) numbered
  change sym.st_info.val = _
  have sum_ : ∀ b k : Fin 16, (16 * b.val % 256 ||| k.val) = 16 * b.val + k.val := by decide
  rw [info,binding_,kind_]
  exact sum_ ⟨b.val,high_⟩ ⟨k.val,low_⟩

set_option maxRecDepth 8192 in
theorem function_kind : ∀ k : Fin 256, (k.val &&& 240 ||| 2) = 16 * (k.val/16) + 2 := by decide

/-- An indirect function that an object of the link defines. It is exported with its resolver, or as an ordinary function at its PLT entry. Then its size is no part of the program. -/
theorem indirect_offers (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {s : bald_input_types.InputSymbolId} (def_ : g.def = .Section s) {obj : bald_input_types.ObjectFile}
    (file : r.files.val[number s.file]? = some obj) {source : Sym} (symbol : obj.symbols.val[number s.sym]? = some source)
    (code : source.st_info &&& 15#u8 = 10#u8) (own : bald_resolve_types.Resolution.is_defsym_alias r.resolution gidx = ok false)
    (inside : source.st_shndx ≠ 0xfff1#u16) (sections : ∀ n ∈ r.sec_shndx.val, n ≠ 0#u16 ∧ n ≠ 0xfff1#u16)
    (addresses : ∀ e ∈ r.by_addr.val, e.2.2 ≠ 0#u16 ∧ e.2.2 ≠ 0xfff1#u16) :
    Gives (Records.entry r gidx off) fun x => ∀ sym, x = .Ok sym → ∀ o : Offer, Seat t rows names numbers i sym o.name →
      (∀ n part places p size, bald_input_types.SymbolId.index s.sym = ok n → bald_input_types.ObjectFile.sym_real_section obj n = ok (some part) →
        r.layout.sections.placements.val[number s.file]? = some places → places.val[number part]? = some p →
        bald_layout_placement.Deletions.remap_size r.layout.relocations.deletions ⟨s.file,part⟩ source.st_value source.st_size = ok size →
        2 < number p.out_sec ∧ o.size = size.val) →
      o.binding = binding r.layout.dynamic.gnu_unique g.rank.val (source.st_info.val/16) → o.loose = true →
      (∀ resolver, bald_output_dyn_entry.ifunc_resolver r.layout obj s source = ok resolver →
        o.value = resolver.val ∧ o.kind = 10 ∨ o.value = (value r gidx).val ∧ o.value ≠ resolver.val ∧ o.kind = 2) →
      (sym.st_value.val = o.value) → o.fixed = false →
      o.visibility = g.visibility.val % 4 → Numbered t numbers i o.tag → t.offers o i = true := by
  refine Gives.imp (IndirectRows.indirect r gidx off g plain at_ def_ file symbol code own) fun x made sym eq o seat where_ binding_ loose which value_ fixed seen numbered => ?_
  obtain ⟨-,other,resolver,resolver_,⟨kind,whole,info,place,one,two,placed,either⟩,-⟩ := made sym eq
  obtain ⟨n,part,places,p,a,b,c,d,index,size⟩ := placed.inside inside
  obtain ⟨real,size_⟩ := where_ n part places p _ a b c d size
  obtain ⟨some_,moves⟩ := sections _ (List.mem_of_getElem? (index real))
  have info_ := info_right g source.st_info r.layout.dynamic.gnu_unique kind (by rw [one]; simpa using two)
  have ten : source.st_info.val % 16 = 10 := by rw [← low,code]; rfl
  have way := which resolver resolver_
  rcases either with ⟨at_1,kind_,index_,whole_⟩ | ⟨at_1,differ,kind_,none_,found,found_,index_⟩
  · have kind' : o.kind = 10 := by
      rcases way with ⟨-,h⟩ | ⟨-,no,-⟩
      · exact h
      · rw [← value_,at_1] at no; exact absurd rfl no
    refine offers_right seat.tables seat.row (small sym) seat.each seat.later seat.name_ (by omega) ?_ (by rw [seen,← other]; rfl)
      (.inl (by rw [size_,← whole_]; rfl)) value_ (fun h => some_ (by rw [← index_]; exact UScalar.eq_of_val_eq h))
      (fun _ => .inr fun h => moves (by rw [← index_]; exact UScalar.eq_of_val_eq h)) (fun h => by rw [fixed] at h; cases h) numbered
    change sym.st_info.val = _
    rw [kind_,info_,binding_,kind',ten]
  · have kind' : o.kind = 2 := by
      rcases way with ⟨same,-⟩ | ⟨-,-,h⟩
      · exact absurd (UScalar.eq_of_val_eq (value_.trans same)) differ
      · exact h
    have good : sym.st_shndx ≠ 0#u16 ∧ sym.st_shndx ≠ 0xfff1#u16 := by
      rw [index_]
      cases found with
      | none => exact ⟨some_,moves⟩
      | some n =>
        obtain ⟨e,mem,rfl⟩ := PlacedSection.section_at_in _ _ _ found_ n rfl
        exact addresses e mem
    refine offers_right seat.tables seat.row (small sym) seat.each seat.later seat.name_ (by omega) ?_ (by rw [seen,← other]; rfl)
      (.inr ⟨loose,congrArg UScalar.val none_⟩) value_ (fun h => good.1 (UScalar.eq_of_val_eq h)) (fun _ => .inr fun h => good.2 (UScalar.eq_of_val_eq h))
      (fun h => by rw [fixed] at h; cases h) numbered
    change sym.st_info.val = _
    rw [kind_,binding_,kind']
    have lt : kind.val < 256 := by scalar_tac
    rw [UScalar.val_or,UScalar.val_and]
    have := function_kind ⟨kind.val,lt⟩
    dsimp only at this
    refine this.trans ?_
    omega

#print axioms imported_asks
#print axioms undefined_asks
#print axioms copied_holds
#print axioms aliased_holds
#print axioms fixed_offers
#print axioms common_offers
#print axioms defined_offers
#print axioms thread_common_offers
#print axioms linker_offers
#print axioms indirect_offers
end RowConditions
