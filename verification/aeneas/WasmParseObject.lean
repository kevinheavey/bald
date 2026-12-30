import WasmParseGroups
import WasmParseImports
import WasmParseRelocs
import WasmLinkParseSections

/-! The parts of an object together. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Module SymbolKind)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Object := bald_wasm_object.object.Object

/-- What the symbols of an object refer to is that of the module: its imports, how much it defines itself, and its segments. -/
structure Referred (o : Object) (m : Module) : Prop where
  functions : List.Forall₂ (Imported fun t e => e = .func t.val) o.imports.val (ofSpace .func m.imports.toList)
  globals : List.Forall₂ (Imported fun t e => e = .global (WasmValues.global t)) o.globals.val (ofSpace .global m.imports.toList)
  tags : List.Forall₂ (Imported fun t e => e = .tag t.val) o.tag_imports.val (ofSpace .tag m.imports.toList)
  tables : List.Forall₂ (Imported fun _ _ => True) o.tables.val (ofSpace .table m.imports.toList)
  ownFunctions : o.functions.val.length = m.functions.size
  ownGlobals : o.defined_globals.val.length = m.globals.size
  ownTags : o.tags.val.length = m.tags.size
  ownTables : o.table_types.val.length = o.tables.val.length + m.tables.size
  data : o.data.val.map (·.bytes.val.length) = m.data.toList.map (·.bytes.size)

theorem pairs_of {item : Std.U32 → WasmLink.External → Prop} {is : List Import} {ws : List WasmLink.Import} (h : List.Forall₂ (Imported item) is ws) :
    is.map pair = ws.map fun x => (x.module,x.name) := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons,ih,pair,a.1,a.2.1]

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- Bald reads the symbols of an object from tables that fit the module. The imports of all kinds are few enough to count. -/
theorem object_tables {o : Object} {m : Module} {ss : _root_.Array WasmLink.Section} (refers : Referred o m) {sections_ : Std.Usize} (count : sections_.val = ss.size)
    (few : o.imports.val.length + o.globals.val.length + o.tag_imports.val.length + o.tables.val.length ≤ Std.Usize.max) :
    ∃ t total, Spread t (UScalar.val total) ∧ WasmLink.Parse.Fits (plain t) (WasmLink.number m ss) ∧
      ∀ r, symbols.read r o sections_ = symbols.read_table r t total := by
  have own := refers.ownTables
  obtain ⟨tags,add1,wadd1,v1⟩ := Straight.plusSize (alloc.vec.Vec.len o.imports) (alloc.vec.Vec.len o.globals) (by simp; omega)
  obtain ⟨tables,add2,wadd2,v2⟩ := Straight.plusSize tags (alloc.vec.Vec.len o.tag_imports) (by rw [v1]; simp; omega)
  obtain ⟨mine,sub,wsub,v3⟩ := Straight.minusSize (alloc.vec.Vec.len o.table_types) (alloc.vec.Vec.len o.tables) (by simp; omega)
  obtain ⟨total,add4,wadd4,v4⟩ := Straight.plusSize tables (alloc.vec.Vec.len o.tables) (by rw [v2,v1]; simp; omega)
  simp only [alloc.vec.Vec.len_val] at v1 v2 v3 v4
  have v1 : tags.val = o.imports.val.length + o.globals.val.length := v1
  have v2 : tables.val = tags.val + o.tag_imports.val.length := v2
  have v3 : mine.val = o.table_types.val.length - o.tables.val.length := v3
  have v4 : total.val = tables.val + o.tables.val.length := v4
  have d1 : (alloc.vec.Vec.deref o.imports).val.length = o.imports.val.length := by rw [deref_val]
  have d2 : (alloc.vec.Vec.deref o.globals).val.length = o.globals.val.length := by rw [deref_val]
  have d3 : (alloc.vec.Vec.deref o.tag_imports).val.length = o.tag_imports.val.length := by rw [deref_val]
  have d4 : (alloc.vec.Vec.deref o.tables).val.length = o.tables.val.length := by rw [deref_val]
  generalize ht : (⟨⟨alloc.vec.Vec.deref o.imports,alloc.vec.Vec.len o.functions,0#usize⟩,
    ⟨alloc.vec.Vec.deref o.globals,alloc.vec.Vec.len o.defined_globals,alloc.vec.Vec.len o.imports⟩,
    ⟨alloc.vec.Vec.deref o.tag_imports,alloc.vec.Vec.len o.tags,tags⟩,⟨alloc.vec.Vec.deref o.tables,mine,tables⟩,
    alloc.vec.Vec.deref o.data,o.memory64,sections_⟩ : symbols.Tables) = t
  refine ⟨t,total,?_,?_,?_⟩
  rotate_left 2
  · intro r
    rw [← ht]
    unfold symbols.read
    first
      | exact (Straight.pass add1 _).trans ((Straight.pass add2 _).trans ((Straight.pass sub _).trans (Straight.pass add4 _)))
      | exact (Straight.pass (congrArg ok wadd1) _).trans ((Straight.pass (congrArg ok wadd2) _).trans
          ((Straight.pass (congrArg ok wsub) _).trans (Straight.pass (congrArg ok wadd4) _)))
  all_goals subst ht
  rotate_left 1
  refine ⟨rfl,?_,?_,?_,?_⟩
  rotate_left 4
  refine ⟨?_,?_⟩
  · intro k
    cases k <;> simp [space] <;> omega
  · intro j k a b la lb e
    cases j <;> cases k <;> simp [space] at la lb e ⊢ <;> omega
  · intro kind space_ is
    cases kind <;> cases is
    · exact (congrArg (List.map pair) (deref_val _)).trans <| (pairs_of refers.functions).trans (WasmLink.Parse.importsIn_list m .func _ _).symm
    · exact (congrArg (List.map pair) (deref_val _)).trans <| (pairs_of refers.globals).trans (WasmLink.Parse.importsIn_list m .global _ _).symm
    · exact (congrArg (List.map pair) (deref_val _)).trans <| (pairs_of refers.tags).trans (WasmLink.Parse.importsIn_list m .tag _ _).symm
    · exact (congrArg (List.map pair) (deref_val _)).trans <| (pairs_of refers.tables).trans (WasmLink.Parse.importsIn_list m .table _ _).symm
  · intro kind space_ is
    cases kind <;> cases is
    · simpa [plain,space,Module.defined,WasmLink.number] using refers.ownFunctions
    · simpa [plain,space,Module.defined,WasmLink.number] using refers.ownGlobals
    · simpa [plain,space,Module.defined,WasmLink.number] using refers.ownTags
    · simp [plain,space,Module.defined,WasmLink.number]; omega
  · simpa [plain,deref_val,WasmLink.number] using refers.data
  · exact count

theorem code_inj {j k : WasmLink.SymbolKind} (h : code j = code k) : j = k := by
  cases j <;> cases k <;> first | rfl | exact absurd h (by decide)

theorem tables_counted {n : WasmLink.Numbered} {l : List Symbol} {rs : List WasmLink.Parse.Read} {xs : List WasmLink.Symbol}
    (rows : List.Forall₂ (fun s x => Rowed s x.row) l rs) (held : List.Forall₂ (Holds n) l xs) :
    rs.countP (·.row.kind = .table) = xs.countP (·.kind == .table) := by
  induction rows generalizing xs with
  | nil => cases held; rfl
  | @cons s x _ _ one _ ih =>
    cases held with | @cons _ w _ _ two rest =>
    rw [List.countP_cons,List.countP_cons,ih rest,code_inj (one.kind.symm.trans two.kind)]
    cases w.kind <;> rfl

/-- **The symbols of an object** are those that the Lean linker reads. -/
theorem object_symbols {o : Object} {m : Module} {ss : _root_.Array WasmLink.Section} (refers : Referred o m) {sections_ : Std.Usize} (count : sections_.val = ss.size)
    (few : o.imports.val.length + o.globals.val.length + o.tag_imports.val.length + o.tables.val.length ≤ Std.Usize.max) (r : Reader) :
    Meets r (WasmLink.vec (WasmLink.symbolEntry (WasmLink.number m ss))) (Gives fun y (xs : _root_.Array WasmLink.Symbol) =>
      List.Forall₂ (Holds (WasmLink.number m ss)) y.rows.val xs.toList ∧ y.tables.val = xs.toList.countP (·.kind == .table)) Fails (symbols.read r o sections_) := by
  obtain ⟨t,total,spread,fits,same⟩ := object_tables refers count few
  intro xs q reads
  obtain ⟨x,run,good | ⟨-,no⟩⟩ := table_reads spread r
  · obtain ⟨r',_,bytes_,-,y,rfl,table⟩ := id good
    obtain ⟨rfl,held⟩ := symbols_held spread fits run reads
    exact ⟨_,(same r).trans run,.inl ⟨r',bytes_,rfl,y,rfl,held,table.tables.trans (tables_counted table.rows held)⟩⟩
  · exact ⟨_,(same r).trans run,.inr no⟩

/-- The chunks of a section lie one after another, since their places were read so. -/
theorem laid_fresh {α : Type} {bytes_ : α → ByteArray} {chunks : Slice Part} {ws : List (Nat × α)}
    (fresh : List.Forall₂ (fun c w => Fresh c w.1 (bytes_ w.2)) chunks.val ws) (apart : ws.Pairwise fun x y => x.1+(bytes_ x.2).size ≤ y.1)
    {q : Nat} (inside : ∀ x ∈ ws, x.1+(bytes_ x.2).size ≤ q) (small : q ≤ Std.Usize.max) : Laid chunks := by
  have same : (places chunks).map (·.item) = ws.map fun w => (⟨w.1,(bytes_ w.2).size⟩ : WasmLink.Parse.Item) := by
    unfold places
    rw [List.map_map]
    generalize chunks.val = l at fresh
    induction fresh with
    | nil => rfl
    | cons a _ ih =>
      simp only [List.map_cons]
      rw [ih (List.pairwise_cons.mp apart).2 fun x mem => inside x (List.mem_cons_of_mem _ mem)]
      simp [placed,WasmLink.Parse.Chunk.item,a.2.1,← a.2.2]
  refine ⟨?_,?_⟩
  · rw [same,WasmLink.Parse.Apart,List.pairwise_map]
    exact apart
  · intro c mem
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    have lt' : i < ws.length := fresh.length_eq ▸ lt
    have is := (List.forall₂_iff_get.mp fresh).2 i lt lt'
    have := inside _ (List.getElem_mem lt')
    have size := congrArg ByteArray.size is.2.2
    simp only [bytes_size,List.get_eq_getElem] at size
    have start := is.2.1
    simp only [List.get_eq_getElem] at start size
    omega

def lone (start : Std.U32) (bytes : Slice Std.U8) : Part where
  bytes := bytes
  start := start
  alignment_and_flags := 0#u8
  retain := false
  relocs := ⟨0#usize,0#usize⟩
  grouped := false
  discarded := false
  tls := false

def two : Slice Part :=
  .from [lone 2#u32 (.from [0#u8,11#u8] (by simp; scalar_tac)),lone 5#u32 (.from [0#u8,1#u8,11#u8] (by simp; scalar_tac))] (by simp; scalar_tac)

/-- Two function bodies in a section of eight bytes, each after its size. -/
theorem two_laid : Laid two := by
  refine laid_fresh (bytes_ := id) (ws := [(2,⟨#[0,11]⟩),(5,⟨#[0,1,11]⟩)]) ?_ (by decide) (q := 8) (by decide) (by scalar_tac)
  unfold two
  rw [Slice.from_val]
  exact .cons ⟨rfl,rfl,by unfold lone; dsimp only; rw [Slice.from_val]; decide⟩ (.cons ⟨rfl,rfl,by unfold lone; dsimp only; rw [Slice.from_val]; decide⟩ .nil)

#print axioms object_symbols
#print axioms laid_fresh
#print axioms two_laid
end WasmParse
