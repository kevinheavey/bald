import WasmLinkInput
import WasmLinkTables

/-! The custom sections that a linker writes: names for debuggers, facts
for the dynamic loader, and the features and tools that made the module.
`custom_exact` and `among_exact` carry each one through a whole module. -/
namespace WasmLink.Tables
open CoreLink

/-- Written as a custom section with the given name. -/
def _root_.CoreLink.Block.custom (c : Block α) (name : String) (v : α) : Result Custom := do
  return ⟨name, ← c.write s!"{name} section" v⟩

/-- Read the first custom section with the given name, if there is one. -/
def _root_.CoreLink.Block.among (c : Block α) (name : String) (customs : Array Custom) : Result (Option α) :=
  match customs.toList.find? (·.name == name) with
  | none => .ok none
  | some s => label name (some <$> c.get s.data)

theorem _root_.CoreLink.Block.among_exact (c : Block α) (h : c.custom name v = .ok s)
    (first : ∀ t ∈ before, t.name ≠ name) :
    c.among name (before ++ s :: after).toArray = .ok (some v) := by
  unfold Block.custom at h
  cases w : c.write s!"{name} section" v with
  | error => simp [w, Bind.bind, Except.bind] at h
  | ok b =>
    simp only [w, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    have : before.find? (·.name == name) = none := by simpa [List.find?_eq_none] using first
    simp [Block.among, List.find?_append, this, c.write_exact w, label, Except.mapError, Functor.map, Except.map]

/-! ### Names -/

/-- Names of numbered items. The numbers increase. -/
abbrev NameMap := Array (Nat × String)

/-- Names within numbered items, such as the locals of each function. -/
abbrev NestedNames := Array (Nat × NameMap)

/-- The `name` section. -/
structure Names where
  module : Option String := none
  functions : NameMap := #[]
  locals : NestedNames := #[]
  labels : NestedNames := #[]
  types : NameMap := #[]
  tables : NameMap := #[]
  memories : NameMap := #[]
  globals : NameMap := #[]
  elements : NameMap := #[]
  data : NameMap := #[]
  fields : NestedNames := #[]
  tags : NameMap := #[]
  deriving DecidableEq, Repr, Inhabited

def increasing (entries : Array (Nat × β)) : Bool :=
  let keys := entries.toList.map (·.1)
  (keys.zip keys.tail).all fun (a, b) => a < b

def nameMap : Codec NameMap := (Codec.u32.pair .name).vec.filter increasing "names out of order"
def nestedNames : Codec NestedNames := (Codec.u32.pair nameMap).vec.filter increasing "names out of order"

def nameParts (n : Names) : List (UInt8 × Option ByteArray) := [
  (0, Codec.name.block.maybe n.module),
  (1, nameMap.block.part n.functions),
  (2, nestedNames.block.part n.locals),
  (3, nestedNames.block.part n.labels),
  (4, nameMap.block.part n.types),
  (5, nameMap.block.part n.tables),
  (6, nameMap.block.part n.memories),
  (7, nameMap.block.part n.globals),
  (8, nameMap.block.part n.elements),
  (9, nameMap.block.part n.data),
  (10, nestedNames.block.part n.fields),
  (11, nameMap.block.part n.tags)]

def names : Block Names where
  put n := frames.put (present (nameParts n)).toArray
  get b := do
    let parts := (← frames.get b).toList
    getParts [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] parts
    let module ← Codec.name.block.findMaybe "module name" (parts.lookup 0)
    let functions ← nameMap.block.find "function names" (parts.lookup 1)
    let locals ← nestedNames.block.find "local names" (parts.lookup 2)
    let labels ← nestedNames.block.find "label names" (parts.lookup 3)
    let types ← nameMap.block.find "type names" (parts.lookup 4)
    let tables ← nameMap.block.find "table names" (parts.lookup 5)
    let memories ← nameMap.block.find "memory names" (parts.lookup 6)
    let globals ← nameMap.block.find "global names" (parts.lookup 7)
    let elements ← nameMap.block.find "element names" (parts.lookup 8)
    let data ← nameMap.block.find "data names" (parts.lookup 9)
    let fields ← nestedNames.block.find "field names" (parts.lookup 10)
    let tags ← nameMap.block.find "tag names" (parts.lookup 11)
    return { module, functions, locals, labels, types, tables, memories, globals, elements, data, fields, tags }
  ok n := frames.ok (present (nameParts n)).toArray && n.module.all Codec.name.ok &&
    [n.functions, n.types, n.tables, n.memories, n.globals, n.elements, n.data, n.tags].all nameMap.ok &&
    [n.locals, n.labels, n.fields].all nestedNames.ok
  exact n h := by
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil] at h
    obtain ⟨⟨⟨size, h0⟩, h1, h4, h5, h6, h7, h8, h9, h11, -⟩, h2, h3, h10, -⟩ := h
    have length : (nameParts n).length = 12 := rfl
    have found (i : Nat) (k : i < 12) := present_lookup (nameParts n)
      (by simp only [nameParts, List.map_cons, List.map_nil]; decide) (List.getElem_mem (length ▸ k))
    rw [frames.exact _ size]
    simp only [Bind.bind, Except.bind]
    rw [getParts_present (parts := nameParts n) (order := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl,
      show (present (nameParts n)).lookup 0 = Codec.name.block.maybe n.module from found 0 (by decide),
      show (present (nameParts n)).lookup 1 = nameMap.block.part n.functions from found 1 (by decide),
      show (present (nameParts n)).lookup 2 = nestedNames.block.part n.locals from found 2 (by decide),
      show (present (nameParts n)).lookup 3 = nestedNames.block.part n.labels from found 3 (by decide),
      show (present (nameParts n)).lookup 4 = nameMap.block.part n.types from found 4 (by decide),
      show (present (nameParts n)).lookup 5 = nameMap.block.part n.tables from found 5 (by decide),
      show (present (nameParts n)).lookup 6 = nameMap.block.part n.memories from found 6 (by decide),
      show (present (nameParts n)).lookup 7 = nameMap.block.part n.globals from found 7 (by decide),
      show (present (nameParts n)).lookup 8 = nameMap.block.part n.elements from found 8 (by decide),
      show (present (nameParts n)).lookup 9 = nameMap.block.part n.data from found 9 (by decide),
      show (present (nameParts n)).lookup 10 = nestedNames.block.part n.fields from found 10 (by decide),
      show (present (nameParts n)).lookup 11 = nameMap.block.part n.tags from found 11 (by decide)]
    simp only [Block.find_maybe Codec.name.block _ h0, Block.find_part nameMap.block _ h1,
      Block.find_part nestedNames.block _ h2, Block.find_part nestedNames.block _ h3,
      Block.find_part nameMap.block _ h4, Block.find_part nameMap.block _ h5,
      Block.find_part nameMap.block _ h6, Block.find_part nameMap.block _ h7,
      Block.find_part nameMap.block _ h8, Block.find_part nameMap.block _ h9,
      Block.find_part nestedNames.block _ h10, Block.find_part nameMap.block _ h11, Pure.pure, Except.pure]

/-! ### Dynamic loading -/

deriving instance DecidableEq for Dylink

/-- Sizes and the base two logarithms of alignments, of memory and then of
the table. -/
def sizes : Codec (Nat × Nat × Nat × Nat) := Codec.u32.pair (Codec.u32.pair (Codec.u32.pair .u32))
def nameList : Block (Array String) := Codec.name.vec.block
def exportFlags : Block (Array (String × Nat)) := (Codec.name.pair .u32).vec.block
def importFlags : Block (Array (String × String × Nat)) := (Codec.name.pair (Codec.name.pair .u32)).vec.block

def dylinkSizes (d : Dylink) : Nat × Nat × Nat × Nat := (d.memorySize, d.memoryAlign, d.tableSize, d.tableAlign)

def dylinkParts (d : Dylink) : List (UInt8 × Option ByteArray) := [
  (1, sizes.block.maybe (some (dylinkSizes d))),
  (2, nameList.part d.needed.toArray),
  (3, exportFlags.part d.exports.toArray),
  (4, importFlags.part d.imports.toArray),
  (5, nameList.part d.runpaths.toArray)]

/-- The `dylink.0` section. -/
def dylink : Block Dylink where
  put d := frames.put (present (dylinkParts d)).toArray
  get b := do
    let parts := (← frames.get b).toList
    getParts [1, 2, 3, 4, 5] parts
    let sizes ← sizes.block.findMaybe "memory and table sizes" (parts.lookup 1)
    let needed ← nameList.find "needed libraries" (parts.lookup 2)
    let exports ← exportFlags.find "export flags" (parts.lookup 3)
    let imports ← importFlags.find "import flags" (parts.lookup 4)
    let runpaths ← nameList.find "library paths" (parts.lookup 5)
    let (memorySize, memoryAlign, tableSize, tableAlign) := sizes.getD (0, 0, 0, 0)
    return { memorySize, memoryAlign, tableSize, tableAlign, needed := needed.toList, exports := exports.toList,
             imports := imports.toList, runpaths := runpaths.toList }
  ok d := frames.ok (present (dylinkParts d)).toArray && sizes.ok (dylinkSizes d) &&
    nameList.ok d.needed.toArray && exportFlags.ok d.exports.toArray && importFlags.ok d.imports.toArray &&
    nameList.ok d.runpaths.toArray
  exact d h := by
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨size, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have length : (dylinkParts d).length = 5 := rfl
    have found (i : Nat) (k : i < 5) := present_lookup (dylinkParts d)
      (by simp only [dylinkParts, List.map_cons, List.map_nil]; decide) (List.getElem_mem (length ▸ k))
    rw [frames.exact _ size]
    simp only [Bind.bind, Except.bind]
    rw [getParts_present (parts := dylinkParts d) (order := [1, 2, 3, 4, 5]) rfl,
      show (present (dylinkParts d)).lookup 1 = sizes.block.maybe (some (dylinkSizes d)) from found 0 (by decide),
      show (present (dylinkParts d)).lookup 2 = nameList.part d.needed.toArray from found 1 (by decide),
      show (present (dylinkParts d)).lookup 3 = exportFlags.part d.exports.toArray from found 2 (by decide),
      show (present (dylinkParts d)).lookup 4 = importFlags.part d.imports.toArray from found 3 (by decide),
      show (present (dylinkParts d)).lookup 5 = nameList.part d.runpaths.toArray from found 4 (by decide)]
    simp only [Block.find_maybe sizes.block (some (dylinkSizes d)) h1, Block.find_part _ _ h2,
      Block.find_part _ _ h3, Block.find_part _ _ h4, Block.find_part _ _ h5, Pure.pure, Except.pure]
    rfl

/-- A finished module and its `dylink.0` facts. -/
def view (b : ByteArray) : Result View := do
  let module ← decode b
  return ⟨module, ← dylink.among "dylink.0" module.customs⟩

/-- A shared module written with some facts is read with the same ones. -/
theorem view_exact {m : Module} (facts : dylink.custom "dylink.0" d = .ok s)
    (h : encode { m with customs := #[s] ++ m.customs } = .ok b) :
    view b = .ok ⟨{ m with customs := #[s] ++ m.customs }, some d⟩ := by
  have := dylink.among_exact (before := []) (after := m.customs.toList) facts (by simp)
  have same : ([] ++ s :: m.customs.toList).toArray = #[s] ++ m.customs := by simp
  rw [same] at this
  simp [view, encode_exact h, Bind.bind, Except.bind, this, Pure.pure, Except.pure]

/-! ### Features and tools -/

/-- The `target_features` section: a prefix and a name for each feature. -/
def targetFeatures : Block (List (Char × String)) :=
  (Codec.pair (.enum [(0x2b, '+'), (0x2d, '-'), (0x3d, '=')] "unknown feature prefix") .name).list.block

/-- The `producers` section: names and versions under `language`,
`processed-by` and `sdk`. -/
def producers : Block (List (String × List (String × String))) :=
  (Codec.name.pair (Codec.name.pair .name).list).list.block

end WasmLink.Tables
