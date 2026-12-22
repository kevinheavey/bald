import WasmLinkTablesItems
import WasmLinkTablesParts

/-! A whole WebAssembly module as bytes. `encode_exact` states that reading
a written module gives back every one of its tables. -/
namespace WasmLink.Tables
open CoreLink

/-- The standard sections in the order that they must have. -/
def order : List UInt8 := [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]

def typeSection : Block (Array FuncType) := funcType.vec.block
def importSection : Block (Array Import) := importEntry.vec.block
def functionSection : Block (Array Nat) := Codec.u32.vec.block
def tableSection : Block (Array TableType) := tableType.vec.block
def memorySection : Block (Array Limits) := limits.vec.block
def tagSection : Block (Array Nat) := tagType.vec.block
def globalSection : Block (Array Global) := globalEntry.vec.block
def exportSection : Block (Array Export) := exportEntry.vec.block
def startSection : Block Nat := Codec.u32.block
def elementSection : Block (Array Element) := elementEntry.vec.block
def countSection : Block Nat := Codec.u32.block
def codeSection : Block (Array ByteArray) := Codec.blob.vec.block
def dataSection : Block (Array Data) := dataEntry.vec.block

/-- A name, then anything. -/
def customSection : Block Custom where
  put c := Codec.name.put c.name ++ c.data
  get b := do
    let (name, start) ← Codec.name.get b 0
    return ⟨name, b.extract start b.size⟩
  ok c := Codec.name.ok c.name
  exact c h := by
    have a := At.whole (Codec.name.put c.name ++ c.data)
    have := a.right.extract
    simp only [Nat.zero_add] at this
    simp [Codec.name.exact _ h _ 0 a.left, Bind.bind, Except.bind, Pure.pure, Except.pure, this]

/-- `dylink.0` has to come before every other section. -/
def Custom.leads (c : Custom) : Bool := c.name == "dylink.0" || c.name == "dylink"

/-- Hints about instructions, such as `metadata.code.branch_hint`, have to
come before the code. -/
def Custom.hints (c : Custom) : Bool := "metadata.code.".toList.isPrefixOf c.name.toList

/-- Custom sections that go first, before the code and last. -/
def leading (m : Module) : List Custom := m.customs.toList.takeWhile Custom.leads
def hinting (m : Module) : List Custom := (m.customs.toList.dropWhile Custom.leads).takeWhile Custom.hints
def trailing (m : Module) : List Custom := (m.customs.toList.dropWhile Custom.leads).dropWhile Custom.hints

theorem customs_split (m : Module) : leading m ++ (hinting m ++ trailing m) = m.customs.toList := by
  simp [leading, hinting, trailing, List.takeWhile_append_dropWhile]

/-- `memory.init` and `data.drop` need the number of segments before the
code. They are only of use with passive segments. -/
def dataCount (m : Module) : Option Nat :=
  if m.data.any fun d => d.placement matches .passive then some m.data.size else none

def beforeCode (m : Module) : List (UInt8 × Option ByteArray) := [
  (1, typeSection.part m.types),
  (2, importSection.part m.imports),
  (3, functionSection.part (m.functions.map (·.type))),
  (4, tableSection.part m.tables),
  (5, memorySection.part m.memories),
  (13, tagSection.part m.tags),
  (6, globalSection.part m.globals),
  (7, exportSection.part m.exports),
  (8, startSection.maybe m.start),
  (9, elementSection.part m.elements),
  (12, countSection.maybe (dataCount m))]

def fromCode (m : Module) : List (UInt8 × Option ByteArray) := [
  (10, codeSection.part (m.functions.map (·.body))),
  (11, dataSection.part m.data)]

def customParts (cs : List Custom) : List Part := cs.map fun c => (0, customSection.put c)

def sections (m : Module) : List Part :=
  customParts (leading m) ++ (present (beforeCode m) ++ (customParts (hinting m) ++
    (present (fromCode m) ++ customParts (trailing m))))

def header : ByteArray := [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00].toByteArray

/-- What a module needs to be written, and the name of each part. -/
def checks (m : Module) : List (Bool × String) := [
  (typeSection.ok m.types, "types"),
  (importSection.ok m.imports, "imports"),
  (functionSection.ok (m.functions.map (·.type)), "function types"),
  (tableSection.ok m.tables, "tables"),
  (memorySection.ok m.memories, "memories"),
  (tagSection.ok m.tags, "tags"),
  (globalSection.ok m.globals, "globals"),
  (exportSection.ok m.exports, "exports"),
  (m.start.all startSection.ok, "start function"),
  (elementSection.ok m.elements, "element segments"),
  ((dataCount m).all countSection.ok, "number of data segments"),
  (codeSection.ok (m.functions.map (·.body)), "function bodies"),
  (dataSection.ok m.data, "data segments"),
  (m.customs.all customSection.ok, "names of custom sections"),
  ((trailing m).all fun c => !Custom.leads c && !Custom.hints c, "order of custom sections"),
  (frames.ok (sections m).toArray, "size of a section")]

/-- The bytes of a module. It fails only for a number or a size that the
format has no room for, a type that it lacks, or a custom section that
stands after ones it must precede. -/
def encode (m : Module) : Result ByteArray :=
  match (checks m).find? (!·.1) with
  | some (_, what) => .error s!"cannot encode the module's {what}"
  | none => .ok (header ++ frames.put (sections m).toArray)

/-- Functions from their types and bodies. -/
def functions (types : Array Nat) (bodies : Array ByteArray) : Result (Array Function) := do
  require (types.size == bodies.size) s!"{types.size} functions have {bodies.size} bodies"
  return Array.zipWith Function.mk types bodies

theorem functions_exact (fs : Array Function) : functions (fs.map (·.type)) (fs.map (·.body)) = .ok fs := by
  have : Array.zipWith Function.mk (fs.map (·.type)) (fs.map (·.body)) = fs := by
    apply Array.ext <;> simp
  simp [functions, require, Bind.bind, Except.bind, Pure.pure, Except.pure, this]

/-- The tables of a module from its standard sections. -/
def tables (parts : List Part) (customs : Array Custom) : Result Module := do
  getParts order parts
  let types ← typeSection.find "type section" (parts.lookup 1)
  let imports ← importSection.find "import section" (parts.lookup 2)
  let signatures ← functionSection.find "function section" (parts.lookup 3)
  let tables ← tableSection.find "table section" (parts.lookup 4)
  let memories ← memorySection.find "memory section" (parts.lookup 5)
  let tags ← tagSection.find "tag section" (parts.lookup 13)
  let globals ← globalSection.find "global section" (parts.lookup 6)
  let exports ← exportSection.find "export section" (parts.lookup 7)
  let start ← startSection.findMaybe "start section" (parts.lookup 8)
  let elements ← elementSection.find "element section" (parts.lookup 9)
  let count ← countSection.findMaybe "data count section" (parts.lookup 12)
  let bodies ← codeSection.find "code section" (parts.lookup 10)
  let data ← dataSection.find "data section" (parts.lookup 11)
  let functions ← functions signatures bodies
  require (count.all (· == data.size)) "wrong number of data segments"
  return { types, imports, functions, tables, memories, tags, globals, exports, start, elements, data, customs }

/-- Read a module. -/
def decode (b : ByteArray) : Result Module := do
  require (header.size ≤ b.size && b.extract 0 header.size == header) "not a WebAssembly module"
  let parts ← frames.get (b.extract header.size b.size)
  let customs ← (parts.toList.filter (·.1 == 0)).mapM fun p => customSection.get p.2
  tables (parts.toList.filter (·.1 != 0)) customs.toArray

theorem customs_kept (cs : List Custom) : (customParts cs).filter (·.1 == 0) = customParts cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [customParts]

theorem customs_dropped (cs : List Custom) : (customParts cs).filter (·.1 != 0) = [] := by
  simp [customParts, List.filter_map, Function.comp_def]

theorem present_kept (parts : List (UInt8 × Option ByteArray)) (h : 0 ∉ parts.map (·.1)) :
    (present parts).filter (·.1 != 0) = present parts ∧ (present parts).filter (·.1 == 0) = [] := by
  have : ∀ p ∈ present parts, p.1 ≠ 0 := by
    intro p m e
    exact h (e ▸ (present_ids parts).subset (List.mem_map_of_mem m))
  constructor
  · simpa [List.filter_eq_self] using this
  · simpa [List.filter_eq_nil_iff] using this

theorem customs_exact (cs : List Custom) (h : ∀ c ∈ cs, customSection.ok c) :
    ((customParts cs).mapM fun p => customSection.get p.2) = .ok cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have rest := ih h.2
    simp only [customParts, List.map_cons, List.mapM_cons, customSection.exact c h.1] at rest ⊢
    simp [rest, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem standard_exact (m : Module) :
    (sections m).filter (·.1 != 0) = present (beforeCode m ++ fromCode m) := by
  have a := (present_kept (beforeCode m) (by simp [beforeCode])).1
  have b := (present_kept (fromCode m) (by simp [fromCode])).1
  simp only [sections, List.filter_append, customs_dropped, a, b, List.nil_append, List.append_nil]
  simp [present]

theorem custom_exact (m : Module) : (sections m).filter (·.1 == 0) = customParts m.customs.toList := by
  have a := (present_kept (beforeCode m) (by simp [beforeCode])).2
  have b := (present_kept (fromCode m) (by simp [fromCode])).2
  simp only [sections, List.filter_append, customs_kept, a, b, List.nil_append]
  simp [customParts, ← customs_split m]

theorem tables_exact (m : Module) (h : ∀ c ∈ checks m, c.1) :
    tables (present (beforeCode m ++ fromCode m)) m.customs = .ok m := by
  have ids : (beforeCode m ++ fromCode m).map (·.1) = order := rfl
  have size : (beforeCode m ++ fromCode m).length = 13 := rfl
  have found (i : Nat) (k : i < 13) := present_lookup (beforeCode m ++ fromCode m) (by rw [ids]; decide)
    (List.getElem_mem (size ▸ k))
  have count : (dataCount m).all (· == m.data.size) := by
    unfold dataCount; split <;> simp
  simp only [checks, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨h1, h2, h3, h4, h5, h13, h6, h7, h8, h9, h12, h10, h11, -⟩ := h
  unfold tables
  rw [getParts_present ids,
    show (present (beforeCode m ++ fromCode m)).lookup 1 = typeSection.part m.types from found 0 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 2 = importSection.part m.imports from found 1 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 3 = functionSection.part (m.functions.map (·.type)) from found 2 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 4 = tableSection.part m.tables from found 3 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 5 = memorySection.part m.memories from found 4 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 13 = tagSection.part m.tags from found 5 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 6 = globalSection.part m.globals from found 6 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 7 = exportSection.part m.exports from found 7 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 8 = startSection.maybe m.start from found 8 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 9 = elementSection.part m.elements from found 9 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 12 = countSection.maybe (dataCount m) from found 10 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 10 = codeSection.part (m.functions.map (·.body)) from found 11 (by decide),
    show (present (beforeCode m ++ fromCode m)).lookup 11 = dataSection.part m.data from found 12 (by decide)]
  simp [Block.find_part, Block.find_maybe, *, Bind.bind, Except.bind, Pure.pure, Except.pure, functions_exact, require]

/-- Reading a written module gives back the module. -/
theorem encode_exact (h : encode m = .ok b) : decode b = .ok m := by
  unfold encode at h
  split at h
  next => cases h
  next none =>
    cases h
    have clean : ∀ c ∈ checks m, c.1 := by simpa using none
    have kept := tables_exact m clean
    have sized : frames.ok (sections m).toArray := clean (_, "size of a section") (by simp [checks])
    have named : ∀ c ∈ m.customs.toList, customSection.ok c := by
      have : m.customs.all customSection.ok := clean (m.customs.all customSection.ok, "names of custom sections")
        (by simp only [checks, List.mem_cons, true_or, or_true])
      rw [Array.all_eq_true_iff_forall_mem] at this
      simpa only [Array.mem_toList_iff] using this
    unfold decode
    rw [ByteArray.extract_append_eq_left rfl]
    rw [ByteArray.extract_append_eq_right rfl (by simp)]
    simp only [ByteArray.size_append, Nat.le_add_right, decide_true, beq_self_eq_true, Bool.and_self,
      frames.exact _ sized, require, ite_true, Bind.bind, Except.bind, custom_exact, standard_exact,
      customs_exact _ named, Array.toArray_toList]
    exact kept

end WasmLink.Tables
