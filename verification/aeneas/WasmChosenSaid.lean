import PlainObject
import WasmSelected

/-! What selection has to know of an object, from what the proofs about Bald's parser say of it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds
open WasmWinner (Object)
open WasmGroups (Place lostOf groupedOf members Tidy place After)
open WasmChosen (placeOf Owned Stands Read Spelled SameFlags)
open WasmReplay (groupsOf isGlobal isDefinition)
open WasmLink (ObjectFile WellFormed SymbolKind)
open WasmLink.Plain (Says SaysSymbol SaysPart Agree)
namespace WasmChosenSaid
set_option linter.unusedSimpArgs false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ]

/-- A short record in full. -/
def wide (c : bald_wasm_object.object.relocations.Compact) : bald_wasm_object.object.Reloc :=
  ⟨c.kind,UScalar.cast .Usize c.offset,c.index,core.convert.num.FromI64I32.from c.addend⟩

def listed : bald_wasm_object.object.relocations.Relocations → List bald_wasm_object.object.Reloc
  | .Compact v => v.val.map wide
  | .Wide v => v.val

plain_object fun o c => ((listed o.relocations).drop c.relocs.start.val).take (c.relocs.end.val - c.relocs.start.val)

theorem spelled {z : Str} {n : String} : Spelled z n ↔ nameOf z = n := by
  have : nameOf z = CoreLink.ofLetters (z.val.map (·.val)) := by
    unfold nameOf CoreLink.spell
    congr 1
    simp [LinkBytes.bytes,LinkBytes.raw]
  rw [this,Spelled]; exact eq_comm

/-! ## Numbers -/

theorem bit4 (n : Nat) : n &&& 0x10 ≠ 0 ↔ n.testBit 4 = true := by
  rw [show 0x10 = 2^4 from rfl,Nat.and_two_pow]
  cases n.testBit 4 <;> simp

theorem bit9 (n : Nat) : n &&& 0x200 ≠ 0 ↔ n.testBit 9 = true := by
  rw [show 0x200 = 2^9 from rfl,Nat.and_two_pow]
  cases n.testBit 9 <;> simp

def numberOf : SymbolKind → Nat
  | .func => 0 | .data => 1 | .global => 2 | .section_ => 3 | .tag => 4 | .table => 5

theorem kind_number {k : Std.U8} {j : SymbolKind} (h : kindOf k = some j) : k.val = numberOf j := by
  unfold kindOf at h
  split at h <;> cases h <;> assumption

/-- The object has as many of each as the file. -/
structure Counted (file : ObjectFile) (o : Object) : Prop where
  imports : o.imports.val.length = file.module.imported .func
  globals : o.globals.val.length = file.module.imported .global
  tags : o.tag_imports.val.length = file.module.imported .tag
  tables : o.tables.val.length = file.module.imported .table
  code : o.code.val.length = file.module.functions.size
  data : o.data.val.length = file.module.data.size
  ownGlobals : o.defined_globals.val.length = file.module.globals.size
  ownTags : o.discarded_tags.val.length = file.module.tags.size

theorem counted {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers) : Counted file o := by
  have few (s : WasmLink.Space) : (WasmLink.Plain.imports file.module s).length = file.module.imported s := by
    unfold WasmLink.Plain.imports WasmLink.Module.imported
    rw [← List.countP_eq_length_filter,_root_.Array.countP_toList]
  have size {α β : Type} {l : List α} {l' : List β} {f : α → β} (e : l.map f = l') : l.length = l'.length := by rw [← e,List.length_map]
  have a := good.code
  have b := good.data
  have c := good.segments
  refine ⟨?_,?_,?_,?_,?_,?_,?_,(congrArg List.length h.discardedTags).trans (by simp)⟩
  · exact (size (l := o.imports.val) h.functionImports).trans (few _)
  · exact (size (l := o.globals.val) h.globalImports).trans (few _)
  · exact (size (l := o.tag_imports.val) h.tagImports).trans (few _)
  · exact (size (l := o.tables.val) h.tableImports).trans ((List.length_map _).trans (few _))
  · exact (size (l := o.code.val) h.code).trans (by simp; omega)
  · exact (size (l := o.data.val) h.data).trans (by simp; omega)
  · exact (size (l := o.defined_globals.val) h.globals).trans (by simp)

/-! ## One symbol -/

/-- What `symbolOk` says of an item that has a number. -/
theorem item_in {m : WasmLink.Module} {x : WasmLink.Symbol} {n : Nat} {space : WasmLink.Space} (good : WasmLink.symbolOk m m.imported x = true) (d : x.definition = .index n)
    (k : x.kind.space = some space) : m.imported space ≤ n ∧ n < m.imported space + m.defined space := by
  unfold WasmLink.symbolOk at good
  rw [d,k] at good
  simp only [Bool.and_eq_true,Option.any_some,decide_eq_true_eq] at good
  exact good.2

theorem item_kind {m : WasmLink.Module} {x : WasmLink.Symbol} {n : Nat} (good : WasmLink.symbolOk m m.imported x = true) (d : x.definition = .index n) :
    x.kind ≠ .data ∧ x.kind ≠ .section_ := by
  unfold WasmLink.symbolOk at good
  rw [d] at good
  constructor <;> intro k <;> rw [k] at good <;> simp [WasmLink.SymbolKind.space] at good

/-- The part of the object that a symbol of the file is, and where it is. -/
theorem place_is {file : ObjectFile} {o : Object} {numbers} (count : Counted file o) {s : WasmWinner.Symbol} {x : WasmLink.Symbol}
    (good : WasmLink.symbolOk file.module file.module.imported x = true) (h : SaysSymbol file numbers (plainSymbol s) x) :
    placeOf o s = match x.definition with
      | .index n => (match x.kind with
        | .func => some (.Function,n - file.module.imported .func)
        | .global => some (.Global,n - file.module.imported .global)
        | .tag => some (.Tag,n - file.module.imported .tag)
        | _ => none)
      | .data segment _ _ => some (.Data,segment)
      | _ => none := by
  have kind : s.kind.val = numberOf x.kind := kind_number h.kind
  have flags : s.flags.val = x.flags := h.flags
  have four : s.flags.val &&& 0x10 ≠ 0 ↔ x.definition = .undefined := (bit4 _).trans h.undefined
  have nine := bit9 s.flags.val
  have def_ := h.definition
  unfold placeOf
  cases d : x.definition with
  | undefined => rw [ite_eq_left (four.mpr d)]
  | index n =>
    rw [ite_eq_right (by rw [four,d]; simp)]
    obtain ⟨k1,k3⟩ := item_kind good d
    have no : ¬ (s.flags.val &&& 3 = 3 ∨ s.flags.val &&& 0x200 ≠ 0) := by
      rintro (e | e)
      · exact h.binding (flags ▸ e)
      · exact k1 (h.fixed (flags ▸ nine.mp e))
    rw [d] at def_
    have def_ : s.index.val = n := def_
    rw [ite_eq_right no,kind,def_,count.imports,count.globals,count.tags]
    cases k : x.kind <;> first | rfl | exact absurd k k1
  | data segment a b =>
    rw [ite_eq_right (by rw [four,d]; simp)]
    rw [d] at def_
    obtain ⟨i,-,-,e⟩ := def_
    have i : s.index.val = segment := i
    have k : x.kind = .data := by
      unfold WasmLink.symbolOk at good
      rw [d] at good
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      exact good.1.2
    have no : ¬ (s.flags.val &&& 3 = 3 ∨ s.flags.val &&& 0x200 ≠ 0) := by
      rintro (e' | e')
      · exact h.binding (flags ▸ e')
      · have := nine.mp e'
        rw [show s.flags.val.testBit 9 = false from e] at this; cases this
    rw [ite_eq_right no,kind,k,i]; rfl
  | absolute a b =>
    rw [ite_eq_right (by rw [four,d]; simp)]
    rw [d] at def_
    have k : x.kind = .data := by
      unfold WasmLink.symbolOk at good
      rw [d] at good
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      exact good.2
    rw [ite_eq_right (by rw [kind,k]; decide),ite_eq_left (.inr (nine.mpr def_.2.2))]
  | custom i =>
    rw [ite_eq_right (by rw [four,d]; simp)]
    have k : x.kind = .section_ := by
      unfold WasmLink.symbolOk at good
      rw [d] at good
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      exact good.1.2
    rw [kind,k,ite_eq_right (by decide)]
    split <;> rfl

theorem importsOf_count (m : WasmLink.Module) (kind : SymbolKind) {space : WasmLink.Space} (k : kind.space = some space) :
    (WasmLink.Meaning.importsOf m kind.test).size = m.imported space := by
  unfold WasmLink.Meaning.importsOf WasmLink.Module.imported
  rw [← _root_.Array.countP_eq_size_filter]
  congr 1
  funext i
  cases kind <;> cases k <;> cases i.item <;> rfl

/-- **What a symbol stands for** in Bald's object and in the file. -/
theorem held_said {file : ObjectFile} {o : Object} {numbers} (count : Counted file o) {s : WasmWinner.Symbol} {x : WasmLink.Symbol}
    (good : WasmLink.symbolOk file.module file.module.imported x = true) (h : SaysSymbol file numbers (plainSymbol s) x) : WasmSelected.heldOf o s = file.held x := by
  have kind : s.kind.val = numberOf x.kind := kind_number h.kind
  have flags : s.flags.val = x.flags := h.flags
  have four : s.flags.val &&& 0x10 ≠ 0 ↔ x.definition = .undefined := (bit4 _).trans h.undefined
  have nine := bit9 s.flags.val
  have def_ := h.definition
  unfold WasmSelected.heldOf WasmLink.ObjectFile.held
  cases d : x.definition with
  | undefined =>
    rw [ite_eq_left (four.mpr d),kind]
    cases x.kind <;> rfl
  | index n =>
    obtain ⟨k1,k3⟩ := item_kind good d
    rw [d] at def_
    have def_ : s.index.val = n := def_
    rw [ite_eq_right (by rw [four,d]; simp),ite_eq_right (fun e => k1 (h.fixed (flags ▸ nine.mp e))),kind,def_,count.imports,count.globals,count.tags,count.tables]
    have own {space} (k : x.kind.space = some space) : file.own x.kind n = some (n - file.module.imported space) := by
      have := (item_in good d k).1
      unfold WasmLink.ObjectFile.own
      dsimp only
      rw [importsOf_count _ _ k,ite_eq_right (by omega)]
    dsimp only
    cases k : x.kind <;> first | exact absurd k k1 | exact absurd k k3 | (rw [k] at own; rw [own rfl]; rfl)
  | data segment a b =>
    rw [d] at def_
    obtain ⟨i,j,-,e⟩ := def_
    have i : s.index.val = segment := i
    have j : s.offset.val = a := j
    have k : x.kind = .data := by
      unfold WasmLink.symbolOk at good
      rw [d] at good
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      exact good.1.2
    rw [ite_eq_right (by rw [four,d]; simp),ite_eq_right (fun e' => by have := nine.mp e'; rw [show s.flags.val.testBit 9 = false from e] at this; cases this),kind,k,i,j]
    rfl
  | absolute a b =>
    rw [d] at def_
    have j : s.offset.val = a := def_.1
    rw [ite_eq_right (by rw [four,d]; simp),ite_eq_left (nine.mpr def_.2.2),j]
  | custom i =>
    have k : x.kind = .section_ := by
      unfold WasmLink.symbolOk at good
      rw [d] at good
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      exact good.1.2
    rw [ite_eq_right (by rw [four,d]; simp),ite_eq_right (fun e => by have := h.fixed (flags ▸ nine.mp e); rw [k] at this; cases this),kind,k]
    rfl

/-! ## Groups -/

/-- The place of a part of the file in Bald's object. -/
def placeAt (m : WasmLink.Module) (numbers : List Nat) : WasmLink.Part → Place
  | .func i => (.Function,i - m.imported .func)
  | .data i => (.Data,i)
  | .custom i => (.Custom,numbers[i]?.getD 0)

theorem part_place {file : ObjectFile} {o : Object} {numbers} (count : Counted file o) {e : bald_wasm_object.object.ComdatKind × Std.U32} {w : WasmLink.Part}
    (h : SaysPart numbers (plainPart e) w) : place o.imports.val.length o.globals.val.length o.tag_imports.val.length e = placeAt file.module numbers w ∧
      (∀ i, w = .func i → e.2.val = i) ∧ (e.1 = .Function ↔ ∃ i, w = .func i) ∧ e.1 ≠ .Global ∧ e.1 ≠ .Tag := by
  obtain ⟨k,v⟩ := e
  rw [count.imports]
  unfold SaysPart at h
  cases w with
  | func i => cases k <;> simp [plainPart] at h; subst h; simp [place,placeAt]
  | data i => cases k <;> simp [plainPart] at h; subst h; simp [place,placeAt]
  | custom i =>
    obtain ⟨n,at_,h⟩ := h
    cases k <;> simp [plainPart] at h
    subst h
    simp [place,placeAt,at_]

/-- Different parts have different places. -/
theorem place_part {file : ObjectFile} {numbers : List Nat} (up : numbers.Pairwise (· < ·)) (few : numbers.length = file.module.customs.size) {v w : WasmLink.Part}
    (hv : WasmLink.partOk file.module file.module.imported v = true) (hw : WasmLink.partOk file.module file.module.imported w = true)
    (same : placeAt file.module numbers v = placeAt file.module numbers w) : v = w := by
  cases v <;> cases w <;> simp [placeAt,WasmLink.partOk] at same hv hw
  · congr 1; omega
  · exact congrArg _ same
  · rename_i i j
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at same
    exact congrArg _ ((List.Nodup.getElem_inj_iff (up.imp fun h => Nat.ne_of_lt h)).mp (by simpa using same))

theorem agree_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : Agree R l l') {a : α} (mem : a ∈ l) : ∃ b ∈ l', R a b := by
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  have lt' : i < l'.length := h.1 ▸ lt
  exact ⟨l'[i],List.getElem_mem lt',h.2 i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')⟩

theorem agree_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : Agree R l l') {b : β} (mem : b ∈ l') : ∃ a ∈ l, R a b := by
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  have lt' : i < l.length := h.1.symm ▸ lt
  exact ⟨l[i],List.getElem_mem lt',h.2 i _ _ (List.getElem?_eq_getElem lt') (List.getElem?_eq_getElem lt)⟩

/-- What a group of Bald's object has of the group of the file. -/
def GroupSaid (file : ObjectFile) (numbers : List Nat) (o : Object) (c : bald_wasm_object.object.Comdat) (w : WasmLink.Comdat) : Prop :=
  nameOf c.name = w.name ∧ members o c = w.parts.map (placeAt file.module numbers) ∧
    ∀ e ∈ c.entries.val, After o.imports.val.length o.globals.val.length o.tag_imports.val.length e

theorem groups_said {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers) :
    List.Forall₂ (GroupSaid file numbers o) o.comdats.val file.comdats := by
  have count := counted good h
  have all_ : Agree _ (o.comdats.val.map fun c => (nameOf c.name,c.entries.val.map plainPart)) file.comdats := h.comdats
  refine List.forall₂_iff_get.mpr ⟨by simpa using all_.1,fun i l1 l2 => ?_⟩
  obtain ⟨name_,parts⟩ := all_.2 i _ _ (by rw [List.getElem?_map,List.getElem?_eq_getElem l1]; rfl) (List.getElem?_eq_getElem l2)
  simp only [List.get_eq_getElem]
  have mem : file.comdats[i] ∈ file.comdats := List.getElem_mem l2
  generalize file.comdats[i] = w at name_ parts mem
  generalize o.comdats.val[i] = c at name_ parts
  dsimp only at name_ parts
  refine ⟨name_,?_,?_⟩
  · unfold members
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_map,List.getElem?_map]
    have len := parts.1
    rw [List.length_map] at len
    by_cases lt : j < c.entries.val.length
    · rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (len ▸ lt)]
      exact congrArg some (part_place count (parts.2 j _ _ (by rw [List.getElem?_map,List.getElem?_eq_getElem lt]; rfl) (List.getElem?_eq_getElem (len ▸ lt)))).1
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]; rfl
  · intro e me
    obtain ⟨p,mp,on⟩ := agree_left parts (List.mem_map_of_mem me)
    obtain ⟨-,value,func,ng,nt⟩ := part_place count on
    have ok_ := good.parts p (List.mem_flatMap.mpr ⟨w,mem,mp⟩)
    obtain ⟨k,v⟩ := e
    unfold After
    cases k with
    | Function =>
      obtain ⟨i,rfl⟩ := func.mp rfl
      simp only [WasmLink.partOk,decide_eq_true_eq] at ok_
      have := value i rfl
      dsimp only at this ⊢
      rw [count.imports]; omega
    | Global => exact absurd rfl ng
    | Tag => exact absurd rfl nt
    | _ => trivial

/-- A part of the file is in a group just if its place is in Bald's group. -/
theorem member_said {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers) {c w} (held : GroupSaid file numbers o c w)
    (mem : w ∈ file.comdats) {p : WasmLink.Part} (ok_ : WasmLink.partOk file.module file.module.imported p = true) :
    placeAt file.module numbers p ∈ members o c ↔ p ∈ w.parts := by
  rw [held.2.1,List.mem_map]
  constructor
  · rintro ⟨q,mq,same⟩
    exact place_part h.ordered.2 h.ordered.1 (good.parts q (List.mem_flatMap.mpr ⟨w,mem,mq⟩)) ok_ same ▸ mq
  · exact fun m => ⟨p,m,rfl⟩

/-! ## The object -/

/-- Bald's symbol for one of the file. -/
theorem symbol_at {file : ObjectFile} {o : Object} {numbers} (h : Says file (said o) numbers) {i : Nat} {x : WasmLink.Symbol} (hx : file.symbols[i]? = some x) :
    ∃ s, o.symbols.val[i]? = some s ∧ SaysSymbol file numbers (plainSymbol s) x := by
  obtain ⟨own,added,e,same,-⟩ := h.symbols
  have e : o.symbols.val.map plainSymbol = own ++ added := e
  rw [← _root_.Array.getElem?_toList] at hx
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have lt' : i < own.length := by rw [same.1]; exact lt
  have at_ := congrArg (·[i]?) e
  simp only [List.getElem?_map,List.getElem?_append_left lt',List.getElem?_eq_getElem lt'] at at_
  obtain ⟨s,hs,is⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨s,hs,is ▸ same.2 i _ _ (List.getElem?_eq_getElem lt') hx⟩

theorem symbol_ok {file : ObjectFile} (good : WellFormed file) {i : Nat} {x : WasmLink.Symbol} (hx : file.symbols[i]? = some x) :
    WasmLink.symbolOk file.module file.module.imported x = true := good.symbols x (_root_.Array.mem_of_getElem? hx)

theorem owned_said {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers) {s : WasmWinner.Symbol} {x : WasmLink.Symbol}
    (ok_ : WasmLink.symbolOk file.module file.module.imported x = true) (is : SaysSymbol file numbers (plainSymbol s) x) : Owned o s := by
  have count := counted good h
  have place_ := place_is count ok_ is
  have kind : s.kind.val = numberOf x.kind := kind_number is.kind
  have def_ := is.definition
  -- An item after the imports of its kind.
  have after (space) (k : x.kind.space = some space) (some_ : (placeOf o s).isSome = true) : ∃ n, x.definition = .index n ∧ s.index.val = n ∧
      file.module.imported space ≤ n ∧ n < file.module.imported space + file.module.defined space := by
    rw [place_] at some_
    cases d : x.definition with
    | index n => rw [d] at def_; exact ⟨n,rfl,def_,item_in ok_ d k⟩
    | data _ _ _ =>
      unfold WasmLink.symbolOk at ok_
      rw [d] at ok_
      simp only [Bool.and_eq_true,beq_iff_eq] at ok_
      rw [ok_.1.2] at k; cases k
    | _ => rw [d] at some_; cases some_
  refine ⟨fun some_ k => ?_,fun some_ k => ?_,fun some_ k => ?_,fun p at_ => ?_⟩
  · obtain ⟨n,-,i,le,-⟩ := after .func (by rw [kind] at k; cases e : x.kind <;> rw [e] at k <;> first | rfl | cases k) some_
    rw [count.imports,i]; exact le
  · obtain ⟨n,-,i,le,-⟩ := after .global (by rw [kind] at k; cases e : x.kind <;> rw [e] at k <;> first | rfl | cases k) some_
    rw [count.globals,i]; exact le
  · obtain ⟨n,-,i,le,-⟩ := after .tag (by rw [kind] at k; cases e : x.kind <;> rw [e] at k <;> first | rfl | cases k) some_
    rw [count.tags,i]; exact le
  · have some_ : (placeOf o s).isSome = true := by rw [at_]; rfl
    have here {α β : Type} {l : List α} {f : α → β} {i : Nat} (lt : i < l.length) : (l[i]?.map f).isSome = true := by rw [List.getElem?_eq_getElem lt]; rfl
    rw [place_] at at_
    cases d : x.definition with
    | index n =>
      rw [d] at at_
      dsimp only at at_
      cases k : x.kind <;> rw [k] at at_ <;> cases at_
      · obtain ⟨m,e,-,lo,hi⟩ := after .func (by rw [k]; rfl) some_
        cases d.symm.trans e
        exact here (by rw [count.code]; change _ < _ + file.module.functions.size at hi; omega)
      · obtain ⟨m,e,-,lo,hi⟩ := after .global (by rw [k]; rfl) some_
        cases d.symm.trans e
        exact here (by rw [count.ownGlobals]; change _ < _ + file.module.globals.size at hi; omega)
      · obtain ⟨m,e,-,lo,hi⟩ := after .tag (by rw [k]; rfl) some_
        cases d.symm.trans e
        change (o.discarded_tags.val[_]?).isSome = true
        rw [List.getElem?_eq_getElem (by rw [count.ownTags]; change _ < _ + file.module.tags.size at hi; omega)]; rfl
    | data segment a b =>
      rw [d] at at_
      cases at_
      unfold WasmLink.symbolOk at ok_
      rw [d] at ok_
      simp only [Bool.and_eq_true] at ok_
      refine here ?_
      rw [count.data]
      cases f : file.module.data[segment]? with
      | none => rw [f] at ok_; cases ok_.2
      | some _ => exact (_root_.Array.getElem?_eq_some_iff.mp f).1
    | _ => rw [d] at at_; cases at_

/-- **What selection needs to know of an object**, if the names of the groups in the file are different and code generation has rejected none. `names` is the one
thing that no reader checks: LLVM gives each group its own. -/
theorem stands_said [Calls σ] {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers)
    (names : (file.comdats.map (·.name)).Nodup) (unrejected : WasmGroups.Unrejected o.rejected_comdats) : Stands file o := by
  have count := counted good h
  have groups_ := groups_said good h
  have two {i j : Nat} (li : i < o.comdats.val.length) (lj : j < o.comdats.val.length) : ∃ (hi : i < file.comdats.length) (hj : j < file.comdats.length),
      GroupSaid file numbers o o.comdats.val[i] file.comdats[i] ∧ GroupSaid file numbers o o.comdats.val[j] file.comdats[j] := by
    have len := groups_.length_eq
    exact ⟨len ▸ li,len ▸ lj,(List.forall₂_iff_get.mp groups_).2 i li (len ▸ li),(List.forall₂_iff_get.mp groups_).2 j lj (len ▸ lj)⟩
  refine ⟨⟨?_,?_,?_,unrejected⟩,?_,?_,?_⟩
  · refine List.pairwise_iff_getElem.mpr fun i j li lj lt e => ?_
    obtain ⟨hi,hj,a,b⟩ := two li lj
    have := (List.pairwise_iff_getElem.mp names) i j (by simpa using hi) (by simpa using hj) lt
    simp only [List.getElem_map] at this
    exact this (by rw [← a.1,← b.1,e])
  · refine List.pairwise_iff_getElem.mpr fun i j li lj lt p mi mj => ?_
    obtain ⟨hi,hj,a,b⟩ := two li lj
    rw [a.2.1] at mi
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mi
    have ok_ := good.parts q (List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,mq⟩)
    have mq' := (member_said good h b (List.getElem_mem hj) ok_).mp mj
    have apart := (List.nodup_flatMap.mp good.groups).2
    exact (List.pairwise_iff_getElem.mp apart) i j hi hj lt mq mq'
  · intro c mc e me
    obtain ⟨w,-,held⟩ := agree_left (R := GroupSaid file numbers o) ⟨groups_.length_eq,fun i a b ha hb => by
      obtain ⟨la,rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨lb,rfl⟩ := List.getElem?_eq_some_iff.mp hb
      exact (List.forall₂_iff_get.mp groups_).2 i la lb⟩ mc
    exact held.2.2 e me
  · intro i x hx
    obtain ⟨s,hs,is⟩ := symbol_at h hx
    exact ⟨s,hs,fun k => spelled.mpr (is.name k),fun m _ => by rw [show s.flags.val = x.flags from is.flags],owned_said good h (symbol_ok good hx) is⟩
  · exact groups_.imp fun c w held => spelled.mpr held.1
  · intro i x s hx hs seen_ def_ z
    obtain ⟨s',hs',is⟩ := symbol_at h hx
    cases hs.symm.trans hs'
    have ok_ := symbol_ok good hx
    have both : Agree (GroupSaid file numbers o) o.comdats.val file.comdats := ⟨groups_.length_eq,fun i a b ha hb => by
      obtain ⟨la,rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨lb,rfl⟩ := List.getElem?_eq_some_iff.mp hb
      exact (List.forall₂_iff_get.mp groups_).2 i la lb⟩
    -- A part of the file that Bald looks for in groups.
    have part {p : WasmLink.Part} (at_ : placeOf o s = some (placeAt file.module numbers p)) (is_ : WasmLink.Meaning.Definition.part? x.kind x.definition = some p)
        (ok_ : WasmLink.partOk file.module file.module.imported p = true) :
        z ∈ groupsOf file x ↔ ∃ c ∈ o.comdats.val, Spelled c.«name» z ∧ ∃ p, placeOf o s = some p ∧ p ∈ members o c := by
      unfold groupsOf
      rw [is_,at_]
      simp only [List.mem_map,List.mem_filter,List.contains_iff_mem,Option.some.injEq,exists_eq_left']
      constructor
      · rintro ⟨w,⟨mw,mp⟩,rfl⟩
        obtain ⟨c,mc,held⟩ := agree_right both mw
        exact ⟨c,mc,spelled.mpr held.1,(member_said good h held mw ok_).mpr mp⟩
      · rintro ⟨c,mc,sp,mp⟩
        obtain ⟨w,mw,held⟩ := agree_left both mc
        exact ⟨w,⟨mw,(member_said good h held mw ok_).mp mp⟩,held.1.symm.trans (spelled.mp sp)⟩
    -- What no group of the file can have is in none.
    have never {k n} (at_ : placeOf o s = some (k,n)) (kind : k = .Global ∨ k = .Tag) (is_ : WasmLink.Meaning.Definition.part? x.kind x.definition = none) :
        z ∈ groupsOf file x ↔ ∃ c ∈ o.comdats.val, Spelled c.«name» z ∧ ∃ p, placeOf o s = some p ∧ p ∈ members o c := by
      unfold groupsOf
      rw [is_,at_]
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨c,mc,-,p,e,mp⟩
      cases e
      obtain ⟨w,mw,held⟩ := agree_left both mc
      rw [held.2.1] at mp
      obtain ⟨q,-,e⟩ := List.mem_map.mp mp
      cases q <;> cases e <;> rcases kind with kind | kind <;> cases kind
    have place_ := place_is count ok_ is
    cases d : x.definition with
    | undefined => simp [isDefinition,d] at def_
    | absolute a b =>
      rw [d] at place_
      unfold groupsOf
      rw [d,place_]
      simp [WasmLink.Meaning.Definition.part?]
    | custom i =>
      have := WasmChosen.seen_kind seen_
      unfold WasmLink.symbolOk at ok_
      rw [d] at ok_
      simp only [Bool.and_eq_true,beq_iff_eq] at ok_
      exact absurd ok_.1.2 this
    | data segment a b =>
      rw [d] at place_
      refine part (p := .data segment) place_ (by rw [d]; rfl) ?_
      unfold WasmLink.symbolOk at ok_
      rw [d] at ok_
      simp only [Bool.and_eq_true] at ok_
      cases f : file.module.data[segment]? with
      | none => rw [f] at ok_; cases ok_.2
      | some _ => exact decide_eq_true (_root_.Array.getElem?_eq_some_iff.mp f).1
    | index n =>
      rw [d] at place_
      dsimp only at place_
      cases k : x.kind with
      | func =>
        rw [k] at place_
        exact part (p := .func n) place_ (by rw [d,k]; rfl) (decide_eq_true (item_in ok_ d (by rw [k]; rfl)))
      | global => rw [k] at place_; exact never place_ (.inl rfl) (by rw [d,k]; rfl)
      | tag => rw [k] at place_; exact never place_ (.inr rfl) (by rw [d,k]; rfl)
      | table =>
        rw [k] at place_
        unfold groupsOf
        rw [d,k,place_]
        simp [WasmLink.Meaning.Definition.part?]
      | data => exact absurd k (item_kind ok_ d).1
      | section_ => exact absurd k (item_kind ok_ d).2

/-- What `Read` says beyond the number of symbols. -/
theorem most_said {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers) :
    (∀ (i : Nat) sy s, file.symbols[i]? = some sy → o.symbols.val[i]? = some s →
      (s.kind.val = 3 ↔ sy.kind = .section_) ∧ (WasmRows.undefined s = true ↔ sy.definition = .undefined) ∧ (sy.definition = .undefined → isGlobal sy = true)) ∧
    (∀ (i : Nat) sy s, file.symbols[i]? = some sy → o.symbols.val[i]? = some s → s.kind.val = 4 → groupsOf file sy = []) ∧
    ∀ p : WasmGroups.Place, p.1 ≠ .Custom ∧ p.1 ≠ .Tag → WasmGroups.groupedOf o p ≠ some true := by
  refine ⟨?_,?_,?_⟩
  · intro i x s hx hs
    obtain ⟨s',hs',is⟩ := symbol_at h hx
    cases hs.symm.trans hs'
    have ok_ := symbol_ok good hx
    have kind : s.kind.val = numberOf x.kind := kind_number is.kind
    refine ⟨?_,?_,fun u => ?_⟩
    · rw [kind]; cases x.kind <;> simp [numberOf]
    · unfold WasmRows.undefined
      rw [decide_eq_true_eq]
      exact (bit4 _).trans is.undefined
    · have k : x.kind ≠ .section_ := by
        intro k
        unfold WasmLink.symbolOk at ok_
        rw [u,k] at ok_
        cases e : x.import_ <;> rw [e] at ok_ <;> cases ok_
      simp [isGlobal,WasmLink.Meaning.Symbol.isLocal,k,is.seen u]
  · intro i x s hx hs k
    obtain ⟨s',hs',is⟩ := symbol_at h hx
    cases hs.symm.trans hs'
    have kind : s.kind.val = numberOf x.kind := kind_number is.kind
    have tag : x.kind = .tag := by rw [kind] at k; cases e : x.kind <;> rw [e] at k <;> exact absurd k (by decide)
    have ok_ := symbol_ok good hx
    unfold groupsOf
    cases d : x.definition with
    | index n => rw [tag]; rfl
    | undefined | absolute _ _ => rfl
    | data _ _ _ | custom _ =>
      unfold WasmLink.symbolOk at ok_
      rw [d,tag] at ok_
      simp at ok_
  · rintro ⟨k,i⟩ - e
    have code (c) (mem : c ∈ o.code.val) : c.grouped = false := by
      have : plainChunk o c ∈ (said o).code := List.mem_map_of_mem mem
      rw [h.code] at this
      obtain ⟨x,-,e⟩ := List.mem_map.mp this
      exact (congrArg (·.grouped) e).symm
    have data (c) (mem : c ∈ o.data.val) : c.grouped = false := by
      have : plainChunk o c ∈ (said o).data := List.mem_map_of_mem mem
      rw [h.data] at this
      obtain ⟨x,-,e⟩ := List.mem_map.mp this
      exact (congrArg (·.grouped) e).symm
    have globals_ (c) (mem : c ∈ o.defined_globals.val) : c.grouped = false := by
      have : plainChunk o c ∈ (said o).globals := List.mem_map_of_mem mem
      rw [h.globals] at this
      obtain ⟨x,-,e⟩ := List.mem_map.mp this
      exact (congrArg (·.grouped) e).symm
    have no {l : List bald_wasm_object.object.Chunk} (all : ∀ c ∈ l, c.grouped = false) : l[i]?.map (·.grouped) ≠ some true := by
      intro e
      obtain ⟨c,at_,g⟩ := Option.map_eq_some_iff.mp e
      rw [all c (List.mem_of_getElem? at_)] at g; cases g
    cases k with
    | Function => exact no code e
    | Data => exact no data e
    | Global => exact no globals_ e
    | _ => cases e

/-- The rest of it, if Bald has no symbol to add. -/
theorem read_said {file : ObjectFile} {o : Object} {numbers} (good : WellFormed file) (h : Says file (said o) numbers)
    (all : ∀ i, ¬ WasmLink.Plain.Unsymboled file i) : Read file o := by
  have size : o.symbols.val.length = file.symbols.size := by
    have := (h.same_symbols all).1
    exact (List.length_map _).symm.trans (this.trans _root_.Array.length_toList)
  obtain ⟨a,b,c⟩ := most_said good h
  exact ⟨size,a,b,c⟩

#print axioms held_said
#print axioms stands_said
#print axioms read_said
end WasmChosenSaid
