import WasmLinkReadObject

/-! What an object file says, for proofs about Bald. Each translation of Bald to Lean has a copy of its own of the type `Object`, and reads it as a
`Plain.Object` here. `Says` relates that to the file as the Lean linker reads it. The proofs of Bald's parser give `Says`, and those of the later steps begin with it. -/
namespace WasmLink.Plain

/-- A function body, a segment, the first value of a global, or a custom section. -/
structure Chunk where
  bytes : ByteArray
  /-- Offsets are from the start of `bytes`. -/
  fixups : List Fixup
  /-- The binary logarithm of the alignment. -/
  align : Nat := 0
  /-- Some relocation needs a table, or a slot of the GOT. -/
  tabled : Bool := false
  retain : Bool := false
  threadLocal : Bool := false
  /-- Selection sets both later. -/
  grouped : Bool := false
  discarded : Bool := false

/-- A symbol, by numbers. What `index`, `offset` and `size` mean depends on the kind and the flags. -/
structure Symbol where
  /-- None for a kind that the Lean linker doesn't know. -/
  kind : Option SymbolKind
  flags : Nat
  index : Nat
  offset : Nat
  size : Nat
  name : String

/-- Bald keeps this much of a table's type. -/
structure Table where
  element : ValType
  min : Nat
  max : Option Nat
  wide : Bool

structure Object where
  functionImports : List Import
  globalImports : List Import
  tagImports : List Import
  /-- Module and name. -/
  tableImports : List (String × String)
  /-- The imported ones come first. -/
  tables : List Table
  /-- The types of the functions, tags and globals that the file defines. -/
  functions : List Nat
  tags : List Nat
  /-- Which tags selection has discarded, as `Chunk.discarded` does for the rest. -/
  discardedTags : List Bool
  globalTypes : List GlobalType
  code : List Chunk
  data : List Chunk
  globals : List Chunk
  /-- The names of the segments, and which of them hold strings, and which are passive. -/
  names : List String
  strings : List Bool
  passive : List Bool
  symbols : List Symbol
  /-- The parts have the numbers of `Part`, but a custom section has its number among all sections. None is a global or tag, which LLVM puts into no group. -/
  comdats : List (String × List (Option Part))
  /-- Priority and symbol. -/
  constructors : List (Nat × Nat)
  /-- The name and the number of each function that the object exports. -/
  exports : List (String × Nat)
  /-- The name and the number of each custom section that Bald keeps. -/
  custom : List (String × Nat × Chunk)

/-- Without the marks of selection. -/
def Chunk.unmarked (c : Chunk) : Chunk := { c with grouped := false, discarded := false }

/-- An object as the parser left it, before selection marked its parts. -/
def Object.unmarked (o : Object) : Object :=
  { o with code := o.code.map (·.unmarked), data := o.data.map (·.unmarked), globals := o.globals.map (·.unmarked), discardedTags := o.discardedTags.map fun _ => false,
           custom := o.custom.map fun x => (x.1, x.2.1, x.2.2.unmarked) }

/-- Relocations that need a table or a slot of the GOT. -/
def tabled (kind : Nat) : Bool := [1, 2, 7, 12, 13, 18, 19, 24].contains kind

/-- The imports in one index space. -/
def imports (m : Module) (space : Space) : List Import := m.imports.toList.filter (·.item.space == space)

/-- Bald reads all other custom sections itself. -/
def keeps (name : String) : Bool := !["linking", "target_features", "name", "producers"].contains name && !name.startsWith "reloc."

/-- A chunk as the parser leaves it. -/
def chunk (bytes : ByteArray) (fs : Array Fixup) : Chunk := { bytes, fixups := fs.toList, tabled := fs.any (tabled ·.kind) }

def segment (d : Data) (w : Segment) (fs : Array Fixup) : Chunk :=
  { chunk d.bytes fs with align := w.align, retain := w.flags.testBit 2, threadLocal := w.flags.testBit 1 }

/-- What `marked` changes in a segment, and what not. -/
theorem marked_segment (w : Segment) : w.marked.name = w.name ∧ w.marked.align = w.align ∧ w.marked.flags.testBit 0 = w.flags.testBit 0 ∧
    w.marked.flags.testBit 2 = w.flags.testBit 2 ∧ w.marked.flags.testBit 1 = w.threadLocal := by
  unfold Segment.marked
  split
  · rename_i on
    have bit (k : Nat) (h : Nat.testBit 2 k = false) : (w.flags ||| 2).testBit k = w.flags.testBit k := by rw [Nat.testBit_or, h, Bool.or_false]
    refine ⟨rfl, rfl, bit 0 (by decide), bit 2 (by decide), ?_⟩
    rw [on, Nat.testBit_or, show Nat.testBit 2 1 = true by decide, Bool.or_true]
  · rename_i off
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    cases h : w.flags.testBit 1 with
    | false => simpa using off
    | true => exact absurd (by simp [Segment.threadLocal, h]) off

/-- `s` is the symbol `x` of the file. `numbers` are those of the module's custom sections among all sections. -/
structure SaysSymbol (file : ObjectFile) (numbers : List Nat) (s : Symbol) (x : WasmLink.Symbol) : Prop where
  kind : s.kind = some x.kind
  flags : s.flags = x.flags
  /-- Bald gives section symbols no name. -/
  name : x.kind ≠ .section_ → s.name = x.name
  undefined : s.flags.testBit 4 = true ↔ x.definition = .undefined
  /-- An undefined symbol has the number of its import in the index space of its kind. -/
  import_ : ∀ i, x.import_ = some i ↔ x.definition = .undefined ∧ ∃ space, x.kind.space = some space ∧ (importsIn file.module space)[s.index]? = some i
  definition : match x.definition with
    | .undefined => True
    | .index i => s.index = i
    | .data segment offset size => s.index = segment ∧ s.offset = offset ∧ s.size = size ∧ s.flags.testBit 9 = false
    | .absolute address size => s.offset = address ∧ s.size = size ∧ s.flags.testBit 9 = true
    | .custom i => numbers[i]? = some s.index
  /-- Bald refuses other files. No symbol is both weak and local. -/
  binding : x.flags &&& 3 ≠ 3
  seen : x.definition = .undefined → x.flags &&& 3 ≠ 2
  /-- Only a variable can have a fixed address. -/
  fixed : x.flags.testBit 9 = true → x.kind = .data

/-- `p` is the part `w` of a group. -/
def SaysPart (numbers : List Nat) (p : Option Part) (w : Part) : Prop :=
  match w with
  | .custom i => ∃ n, numbers[i]? = some n ∧ p = some (.custom n)
  | w => p = some w

/-- Two lists have the same length and agree at each place. -/
def Agree (R : α → β → Prop) (l : List α) (l' : List β) : Prop :=
  l.length = l'.length ∧ ∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → R a b

/-- Import `i` of the tables is the table of functions. It has no symbol, though another table has one. -/
structure Unsymboled (file : ObjectFile) (i : Nat) : Prop where
  function : ((imports file.module .table)[i]?).any (·.name == "__indirect_function_table") = true
  other : file.symbols.any (·.kind == .table) = true
  none : ∀ s ∈ file.symbols, s.kind = .table → ∀ k, s.import_ = some k → (importsIn file.module .table)[i]? ≠ some k

/-- **What an object of Bald's says is what its file says.** -/
structure Says (file : ObjectFile) (o : Object) (numbers : List Nat) : Prop where
  functionImports : o.functionImports = imports file.module .func
  globalImports : o.globalImports = imports file.module .global
  tagImports : o.tagImports = imports file.module .tag
  tableImports : o.tableImports = (imports file.module .table).map fun i => (i.module, i.name)
  tables : o.tables = ((imports file.module .table).filterMap (fun i => match i.item with | .table t => some t | _ => none) ++ file.module.tables.toList).map
    fun t => ⟨t.element, t.limits.min, t.limits.max, t.limits.wide⟩
  functions : o.functions = file.module.functions.toList.map (·.type)
  tags : o.tags = file.module.tags.toList
  discardedTags : o.discardedTags = file.module.tags.toList.map fun _ => false
  globalTypes : o.globalTypes = file.module.globals.toList.map (·.type)
  code : o.code = (file.module.functions.toList.zip file.code.toList).map fun x => chunk x.1.body x.2
  data : o.data = ((file.module.data.toList.zip file.segments.toList).zip file.data.toList).map fun x => segment x.1.1 x.1.2 x.2
  globals : o.globals = file.module.globals.toList.map fun g => { bytes := g.init, fixups := [] }
  names : o.names = file.segments.toList.map (·.name)
  strings : o.strings = file.segments.toList.map (·.flags.testBit 0)
  passive : o.passive = file.module.data.toList.map (·.placement matches .passive)
  /-- LLVM leaves out the symbol of the table of functions if a file has assembly for the whole module and LTO made it. Bald then adds one at the end. -/
  symbols : ∃ own added, o.symbols = own ++ added ∧ Agree (SaysSymbol file numbers) own file.symbols.toList ∧
    (added = [] ∨ ∃ i, added = [⟨some .table, 0x90, i, 0, 0, "__indirect_function_table"⟩] ∧ Unsymboled file i)
  comdats : Agree (fun c w => c.1 = w.name ∧ Agree (SaysPart numbers) c.2 w.parts) o.comdats file.comdats
  constructors : o.constructors = file.inits
  exports : o.exports = file.module.exports.toList.map fun e => (e.name, e.index)
  /-- Bald refuses other exports. -/
  exported : ∀ e ∈ file.module.exports, e.space = .func
  /-- The custom sections are in their order. -/
  ordered : numbers.length = file.module.customs.size ∧ numbers.Pairwise (· < ·)
  custom : o.custom = ((numbers.zip (file.module.customs.toList.zip file.custom.toList)).filter fun x => keeps x.2.1.name).map
    fun x => (x.2.1.name, x.1, chunk x.2.1.data x.2.2)

/-- The chunk at a place, if the list `l` says what the file has in each. -/
theorem chunk_at {α β γ : Type} {l : List β} {plain : β → γ} {items : List α} {all : List (Array Fixup)} {say : α → Array Fixup → γ}
    (same : l.map plain = (items.zip all).map fun x => say x.1 x.2) {n : Nat} {item : α} {fs : Array Fixup} (one : items[n]? = some item) (at_ : all[n]? = some fs) :
    ∃ c, l[n]? = some c ∧ plain c = say item fs := by
  have pair : (items.zip all)[n]? = some (item, fs) := List.getElem?_zip_eq_some.mpr ⟨one, at_⟩
  have here := congrArg (·[n]?) same
  simp only [List.getElem?_map, pair] at here
  exact Option.map_eq_some_iff.mp here

/-- What says what its file says has no marks, so a proof that allows marks also covers it. -/
theorem Says.unmarked {file : ObjectFile} {o : Object} {numbers : List Nat} (h : Says file o numbers) : Says file o.unmarked numbers := by
  have same {l : List Chunk} (none : ∀ c ∈ l, c.grouped = false ∧ c.discarded = false) : l.map (·.unmarked) = l := by
    refine (List.map_congr_left fun c mem => ?_).trans (List.map_id l)
    obtain ⟨a, b⟩ := none c mem
    cases c; cases a; cases b; rfl
  have code := h.code
  have data := h.data
  have globals := h.globals
  have custom := h.custom
  have tags := h.discardedTags
  refine { h with code := ?_, data := ?_, globals := ?_, discardedTags := ?_, custom := ?_ }
  · show o.discardedTags.map _ = _
    rw [tags, List.map_map]; rfl
  · exact (same (by rw [code]; intro c mem; obtain ⟨x, -, rfl⟩ := List.mem_map.mp mem; exact ⟨rfl, rfl⟩)).trans code
  · exact (same (by rw [data]; intro c mem; obtain ⟨x, -, rfl⟩ := List.mem_map.mp mem; exact ⟨rfl, rfl⟩)).trans data
  · exact (same (by rw [globals]; intro c mem; obtain ⟨x, -, rfl⟩ := List.mem_map.mp mem; exact ⟨rfl, rfl⟩)).trans globals
  · show o.custom.map _ = _
    rw [custom, List.map_map]; rfl

/-- The object's symbol for one of the file. -/
theorem Says.symbol_at {file : ObjectFile} {o : Object} {numbers : List Nat} (h : Says file o numbers) {i : Nat} {x : WasmLink.Symbol} (hx : file.symbols[i]? = some x) :
    ∃ s, o.symbols[i]? = some s ∧ SaysSymbol file numbers s x := by
  obtain ⟨own, added, e, same, -⟩ := h.symbols
  rw [← Array.getElem?_toList] at hx
  have lt : i < own.length := by rw [same.1]; exact (List.getElem?_eq_some_iff.mp hx).1
  exact ⟨own[i], by rw [e, List.getElem?_append_left lt, List.getElem?_eq_getElem lt], same.2 i _ _ (List.getElem?_eq_getElem lt) hx⟩

/-- An item that the file defines has a number after those of the imports. -/
theorem after_imports {m : Module} {x : WasmLink.Symbol} {n : Nat} {space : Space} (good : symbolOk m m.imported x = true) (d : x.definition = .index n)
    (k : x.kind.space = some space) : (imports m space).length ≤ n := by
  unfold symbolOk at good
  rw [d, k] at good
  simp only [Bool.and_eq_true, Option.any_some, decide_eq_true_eq] at good
  have count : (imports m space).length = m.imported space := by
    unfold imports Module.imported
    rw [← List.countP_eq_length_filter, Array.countP_toList]
  rw [count]; exact good.2.1

/-- What a symbol of the kind `kind` that isn't undefined is about has a number after those of the imports. -/
theorem Says.numbered {file : ObjectFile} {o : Object} {numbers : List Nat} (good : WellFormed file) (h : Says file o numbers) {s : Symbol} (mem : s ∈ o.symbols)
    (own : s.flags.testBit 4 = false) {kind : SymbolKind} (is : s.kind = some kind) (k : kind = .func ∨ kind = .global ∨ kind = .tag) {space : Space} (sp : kind.space = some space) :
    (imports file.module space).length ≤ s.index := by
  obtain ⟨own_, added, e, same, more⟩ := h.symbols
  rw [e] at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    have lt' : i < file.symbols.toList.length := same.1 ▸ lt
    have says := same.2 i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')
    have ok := good.symbols file.symbols.toList[i] (by simp)
    generalize file.symbols.toList[i] = x at says ok
    have kx : x.kind = kind := Option.some.inj (says.kind.symm.trans is)
    cases d : x.definition with
    | index n =>
      have := says.definition
      rw [d] at this
      exact (show own_[i].index = n from this) ▸ after_imports ok d (kx ▸ sp)
    | undefined => exact absurd (says.undefined.mpr d) (by rw [own]; decide)
    | _ =>
      unfold symbolOk at ok
      rw [d, kx] at ok
      rcases k with rfl | rfl | rfl <;> simp at ok
  · rcases more with rfl | ⟨i, rfl, -⟩
    · cases mem
    · rw [List.mem_singleton.mp mem] at is
      rcases k with rfl | rfl | rfl <;> cases is

/-- Most files have the symbols that they need. -/
theorem Says.same_symbols {file : ObjectFile} {o : Object} {numbers : List Nat} (h : Says file o numbers) (all : ∀ i, ¬ Unsymboled file i) :
    Agree (SaysSymbol file numbers) o.symbols file.symbols.toList := by
  obtain ⟨own, added, e, same, rfl | ⟨i, -, bad⟩⟩ := h.symbols
  · rw [e, List.append_nil]; exact same
  · exact absurd bad (all i)

end WasmLink.Plain
