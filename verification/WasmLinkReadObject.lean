import WasmLinkReadModule
import WasmLinkReloc
import WasmLinkTablesCustom
import Std.Data.HashSet.Lemmas

/-! Read a WebAssembly object file: the symbols, segments, COMDAT groups and
constructors in its `linking` section, its `target_features`, and the
relocations in its `reloc.*` sections. `readObject_wellFormed` says what
a linker may rely on in the result. -/
namespace WasmLink
open CoreLink Tables

def External.space : External → Space
  | .func _ => .func | .table _ => .table | .memory _ => .memory
  | .global _ => .global | .tag _ => .tag

/-- The index space of a kind of symbol. -/
def SymbolKind.space : SymbolKind → Option Space
  | .func => some .func | .global => some .global | .tag => some .tag | .table => some .table
  | .data | .section_ => none

/-- The number of imports in an index space, which come first in it. -/
def Module.imported (m : Module) (s : Space) : Nat := m.imports.countP (·.item.space == s)

/-- The number of items in an index space that the module itself defines. -/
def Module.defined (m : Module) : Space → Nat
  | .func => m.functions.size | .table => m.tables.size | .memory => m.memories.size
  | .global => m.globals.size | .tag => m.tags.size

/-! What a linker may rely on. -/

/-- The symbol's definition or import exists and has the right kind.
The import counts are a parameter so that they are computed only once. -/
def symbolOk (m : Module) (imported : Space → Nat) (s : Symbol) : Bool :=
  match s.definition with
  | .undefined =>
    match s.kind.space, s.import_ with
    | some space, some i => (m.imports[i]?).any (·.item.space == space)
    | none, none => s.kind == .data
    | _, _ => false
  | .index n =>
    s.import_.isNone && s.kind.space.any fun space =>
      decide (imported space ≤ n ∧ n < imported space+m.defined space)
  | .data segment offset _ =>
    s.import_.isNone && s.kind == .data && (m.data[segment]?).any (offset ≤ ·.bytes.size)
  | .absolute _ _ => s.import_.isNone && s.kind == .data
  | .custom i => s.import_.isNone && s.kind == .section_ && decide (i < m.customs.size)

/-- What the group holds is defined in this file. -/
def partOk (m : Module) (imported : Space → Nat) : Part → Bool
  | .func i => decide (imported .func ≤ i ∧ i < imported .func+m.functions.size)
  | .data i => decide (i < m.data.size)
  | .custom i => decide (i < m.customs.size)

/-- Every table has a symbol, except the imported table of functions of old files. So code that has a table's number without a relocation
can only mean that one. -/
def tablesOk (file : ObjectFile) : Bool :=
  (file.module.imports.toList.zipIdx.all fun (i, k) => i.item.space != .table || i.name == "__indirect_function_table" ||
    file.symbols.any fun s => s.kind == .table && s.import_ == some k) &&
  (List.range file.module.tables.size).all fun k =>
    file.symbols.any fun s => s.kind == .table && s.definition == .index (file.module.imported .table+k)

/-- The relocation's target exists and suits its type. -/
def targetOk (file : ObjectFile) (f : Fixup) (r : Rule) : Bool :=
  match f.target with
  | .type i => r.accepts none && decide (i < file.module.types.size)
  | .symbol i => (file.symbols[i]?).any fun s => r.accepts (some s.kind)

/-- Fields after position `p`, in order and without overlap, within `size`
bytes, each with a target that exists. -/
def Fields (file : ObjectFile) (size : Nat) : Nat → List Fixup → Prop
  | _, [] => True
  | p, f :: rest => ∃ r, rule f.kind = some r ∧ p ≤ f.offset ∧ f.offset+r.field.width ≤ size ∧
      targetOk file f r = true ∧ Fields file size (f.offset+r.field.width) rest

def local_ (s : Symbol) : Bool := s.flags &&& 3 == 2

/-- Every reference between the parts of an object file resolves. -/
structure WellFormed (file : ObjectFile) : Prop where
  symbols : ∀ s ∈ file.symbols, symbolOk file.module file.module.imported s = true
  /-- Only local symbols can share a name. -/
  names : ((file.symbols.toList.filter (!local_ ·)).map (·.name)).Nodup
  tables : tablesOk file = true
  segments : file.segments.size = file.module.data.size
  code : file.code.size = file.module.functions.size
  data : file.data.size = file.module.data.size
  custom : file.custom.size = file.module.customs.size
  codeFields : ∀ x ∈ file.module.functions.toList.zip file.code.toList,
    Fields file x.1.body.size 0 x.2.toList
  dataFields : ∀ x ∈ file.module.data.toList.zip file.data.toList,
    Fields file x.1.bytes.size 0 x.2.toList
  customFields : ∀ x ∈ file.module.customs.toList.zip file.custom.toList,
    Fields file x.1.data.size 0 x.2.toList
  parts : ∀ p ∈ file.comdats.flatMap (·.parts), partOk file.module file.module.imported p = true
  /-- Nothing belongs to two groups. -/
  groups : (file.comdats.flatMap (·.parts)).Nodup
  inits : ∀ x ∈ file.inits, (file.symbols[x.2]?).any (·.kind == .func) = true

/-! The check, and the proof that it implies the above. -/

/-- The first value that occurs twice. -/
def repeated [BEq α] [Hashable α] : List α → Std.HashSet α → Option α
  | [], _ => none
  | x :: xs, seen => if seen.contains x then some x else repeated xs (seen.insert x)

def checkFields (file : ObjectFile) (size : Nat) : Nat → List Fixup → Result Unit
  | _, [] => .ok ()
  | p, f :: rest =>
    match rule f.kind with
    | none => .error s!"unknown relocation type {f.kind}"
    | some r =>
      if p ≤ f.offset ∧ f.offset+r.field.width ≤ size then
        if targetOk file f r then checkFields file size (f.offset+r.field.width) rest
        else .error s!"relocation type {f.kind} has an invalid target {repr f.target}"
      else .error s!"relocation at {f.offset} is out of order or outside its contents"

@[macro_inline] private def importCounts (m : Module) : Space → Nat :=
  let func := m.imported .func
  let table := m.imported .table
  let memory := m.imported .memory
  let global := m.imported .global
  let tag := m.imported .tag
  fun | .func => func | .table => table | .memory => memory | .global => global | .tag => tag

private theorem importCounts_eq (m : Module) : importCounts m = m.imported := by
  funext s; cases s <;> rfl

def audit (file : ObjectFile) : Result Unit := do
  let m := file.module
  let imported := importCounts m
  each file.symbols.toList fun s => require (symbolOk m imported s) s!"symbol {s.name} has an invalid definition"
  require (repeated ((file.symbols.toList.filter (!local_ ·)).map (·.name)) ∅).isNone
    "two symbols that are not local share a name"
  require (tablesOk file) "a table has no symbol"
  require (file.segments.size == m.data.size) "wrong number of segment names"
  require (file.code.size == m.functions.size && file.data.size == m.data.size &&
    file.custom.size == m.customs.size) "relocations do not match the contents"
  each (m.functions.toList.zip file.code.toList) fun x => label "code" (checkFields file x.1.body.size 0 x.2.toList)
  each (m.data.toList.zip file.data.toList) fun x => label "data" (checkFields file x.1.bytes.size 0 x.2.toList)
  each (m.customs.toList.zip file.custom.toList) fun x => label x.1.name (checkFields file x.1.data.size 0 x.2.toList)
  let parts := file.comdats.flatMap (·.parts)
  each parts fun p => require (partOk m imported p) "invalid item in a COMDAT group"
  require (repeated parts ∅).isNone "an item is in two COMDAT groups"
  each file.inits fun x => require ((file.symbols[x.2]?).any (·.kind == .func)) "a constructor is not a function"

theorem label_ok {path : String} {r : Result α} {x : α} (h : label path r = .ok x) : r = .ok x := by
  cases r <;> simp_all [label, Except.mapError]

private theorem repeated_none [BEq α] [Hashable α] [LawfulBEq α] {xs : List α} {seen : Std.HashSet α}
    (h : repeated xs seen = none) : xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [repeated] at h
    split at h
    · simp at h
    · rename_i fresh
      obtain ⟨apart, new⟩ := ih h
      simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at new
      refine ⟨List.nodup_cons.2 ⟨fun mem => (new x mem).1 rfl, apart⟩, fun y mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · simpa using fresh
      · exact (new y mem).2

private theorem checkFields_ok {file : ObjectFile} {size p : Nat} {fs : List Fixup}
    (h : checkFields file size p fs = .ok ()) : Fields file size p fs := by
  induction fs generalizing p with
  | nil => trivial
  | cons f fs ih =>
    rw [checkFields] at h
    split at h
    · simp at h
    · rename_i r known
      split at h
      · rename_i inside
        split at h
        · rename_i good
          exact ⟨r, known, inside.1, inside.2, good, ih h⟩
        · simp at h
      · simp at h

theorem audit_ok {file : ObjectFile} (h : audit file = .ok ()) : WellFormed file := by
  simp only [audit, importCounts_eq] at h
  obtain ⟨_, symbols, h⟩ := bind_ok.1 h
  obtain ⟨_, names, h⟩ := bind_ok.1 h
  obtain ⟨_, tables, h⟩ := bind_ok.1 h
  obtain ⟨_, segments, h⟩ := bind_ok.1 h
  obtain ⟨_, sizes, h⟩ := bind_ok.1 h
  obtain ⟨_, code, h⟩ := bind_ok.1 h
  obtain ⟨_, data, h⟩ := bind_ok.1 h
  obtain ⟨_, custom, h⟩ := bind_ok.1 h
  obtain ⟨_, parts, h⟩ := bind_ok.1 h
  obtain ⟨_, groups, inits⟩ := bind_ok.1 h
  have sizes := require_ok.1 sizes
  simp only [Bool.and_eq_true, beq_iff_eq] at sizes
  exact {
    symbols := fun s mem => require_ok.1 (each_ok symbols s (Array.mem_toList_iff.2 mem))
    names := (repeated_none (Option.isNone_iff_eq_none.1 (require_ok.1 names))).1
    tables := require_ok.1 tables
    segments := by simpa using require_ok.1 segments
    code := sizes.1.1
    data := sizes.1.2
    custom := sizes.2
    codeFields := fun x mem => checkFields_ok (label_ok (each_ok code x mem))
    dataFields := fun x mem => checkFields_ok (label_ok (each_ok data x mem))
    customFields := fun x mem => checkFields_ok (label_ok (each_ok custom x mem))
    parts := fun p mem => require_ok.1 (each_ok parts p mem)
    groups := (repeated_none (Option.isNone_iff_eq_none.1 (require_ok.1 groups))).1
    inits := fun x mem => require_ok.1 (each_ok inits x mem) }

/-! Decoding. -/

/-- The positions in `Module.imports` of the imports in one index space. -/
def importsIn (m : Module) (space : Space) : Array Nat :=
  (Array.range m.imports.size).filter fun i => (m.imports[i]?).any (·.item.space == space)

/-- What records refer to by number. -/
structure Numbered where
  module : Module
  sections : Array Section
  /-- For each section in the file, its position among the custom ones. -/
  customs : Array (Option Nat)
  func : Array Nat
  global : Array Nat
  tag : Array Nat
  table : Array Nat

def number (m : Module) (sections : Array Section) : Numbered where
  module := m
  sections := sections
  customs := (sections.foldl (init := (#[], 0)) fun (found, n) s =>
    if s.id == 0 then (found.push (some n), n+1) else (found.push none, n)).1
  func := importsIn m .func
  global := importsIn m .global
  tag := importsIn m .tag
  table := importsIn m .table

def Numbered.custom (t : Numbered) (section_ : Nat) : Get Nat :=
  match t.customs[section_]? with
  | some (some i) => return i
  | _ => .fail s!"section {section_} is not a custom section"

private def index32 : Get Nat := Codec.u32.get
private def index64 : Get Nat := (Codec.unsigned 64).get
private def name : Get String := Codec.name.get

/-- A symbol that has an index in an index space. -/
def indexed (t : Numbered) (kind : SymbolKind) (imports : Array Nat) (flags : Nat) : Get Symbol := do
  let index ← index32
  let undefined := flags.testBit 4
  let explicit ← if !undefined || flags.testBit 6 then some <$> name else pure none
  if !undefined then
    return { name := explicit.getD "", kind, definition := .index index, import_ := none, flags }
  if flags.testBit 0 && (kind == .global || kind == .table) then
    .fail "an undefined global or table cannot be weak"
  else match imports[index]? with
    | none => .fail s!"undefined symbol {index} is not an import"
    | some i =>
      return { name := explicit.getD ((t.module.imports[i]?).elim "" (·.name)),
               kind, definition := .undefined, import_ := some i, flags }

def symbolEntry (t : Numbered) : Get Symbol := do
  let kind ← Get.byte
  let flags ← index32
  Get.check (flags < 0x400 && flags &&& 3 != 3) s!"unknown symbol flags {flags}"
  match kind with
  | 0 => indexed t .func t.func flags
  | 1 =>
    let name ← name
    let definition ← if flags.testBit 4 then pure .undefined else do
      let segment ← index32
      let offset ← index64
      let size ← index64
      pure (if flags.testBit 9 then .absolute offset size else .data segment offset size)
    return { name, kind := .data, definition, import_ := none, flags }
  | 2 => indexed t .global t.global flags
  | 3 =>
    Get.check (flags &&& 3 == 2) "a section symbol must be local"
    let i ← t.custom (← index32)
    return { name := (t.module.customs[i]?).elim "" (·.name), kind := .section_,
             definition := .custom i, import_ := none, flags }
  | 4 => indexed t .tag t.tag flags
  | 5 => indexed t .table t.table flags
  | c => .fail s!"unknown kind of symbol {c}"

def segmentEntry : Get Segment := do
  let segment : Segment := { name := ← name, align := ← index32, flags := ← index32 }
  Get.check (segment.flags < 8) s!"unknown segment flags {segment.flags}"
  return segment

def comdatEntry (t : Numbered) : Get Comdat := do
  let name ← name
  Get.check ((← index32) == 0) "unknown COMDAT flags"
  let part : Get Part := do
    match ← Get.byte with
    | 0 => return .data (← index32)
    | 1 => return .func (← index32)
    | 5 => return .custom (← t.custom (← index32))
    | c => .fail s!"unknown COMDAT item {c}"
  return { name, parts := (← vec part).toList }

/-- A relocation with its offset in the contents of a section. -/
def relocEntry : Get Fixup := do
  let kind := (← Get.byte).toNat
  match rule kind with
  | none => .fail s!"unknown relocation type {kind}"
  | some r =>
    let offset ← index32
    let index ← index32
    let addend ← if r.adds then getSigned r.field.bits else pure 0
    return { offset, kind, target := if r.accepts none then .type index else .symbol index, addend }

/-- The last of the increasing `starts` that is not after `offset`, found
between `low` and `high`. The first argument bounds the steps. -/
def lastStart (starts : Array Nat) (offset : Nat) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | n+1, low, high =>
    if low+1 < high then
      let middle := (low+high)/2
      if (starts[middle]?).any (· ≤ offset) then lastStart starts offset n middle high
      else lastStart starts offset n low middle
    else low

/-- Divide a section's relocations among the items that contain them.
`checkFields` later rejects one that is not inside its item. -/
def divide (starts : Array Nat) (fixups : Array Fixup) : Result (Array (Array Fixup)) :=
  fixups.foldlM (init := starts.map fun _ => #[]) fun found f => do
    let i := lastStart starts f.offset (starts.size.log2+2) 0 starts.size
    match starts[i]? with
    | none => .error s!"relocation at {f.offset} is outside the section's items"
    | some start =>
      require (start ≤ f.offset) s!"relocation at {f.offset} is outside the section's items"
      return found.modify i (·.push { f with offset := f.offset-start })

/-- Relocations grouped by what they apply to. -/
structure Fixups where
  code : Array (Array Fixup)
  data : Array (Array Fixup)
  custom : Array (Array Fixup)
  /-- Section numbers that already have relocations. -/
  seen : List Nat := []

def increasing : Nat → List Fixup → Bool
  | _, [] => true
  | p, f :: rest => p ≤ f.offset && increasing f.offset rest

def addRelocs (t : Numbered) (found : Fixups) (c : Custom) : Result Fixups :=
  if !c.name.startsWith "reloc." then .ok found else label c.name do
    let (target, fixups) ← whole (do return (← index32, ← vec relocEntry)) c.data
    require (!found.seen.contains target) s!"section {target} already has relocations"
    require (increasing 0 fixups.toList) "relocations are out of order"
    let found := { found with seen := target :: found.seen }
    match t.sections[target]?, t.customs[target]? with
    | some { id := 10, contents, .. }, _ =>
      let starts ← itemStarts (ending Codec.blob.get id) contents (t.module.functions.map (·.body))
      return { found with code := ← divide starts fixups }
    | some { id := 11, contents, .. }, _ =>
      let starts ← itemStarts (ending dataEntry.get (·.bytes)) contents (t.module.data.map (·.bytes))
      return { found with data := ← divide starts fixups }
    | _, some (some i) => return { found with custom := found.custom.modify i fun _ => fixups }
    | _, _ => .error s!"relocations for section {target} are not supported"

/-- Fail if several custom sections have a name that must be unique. -/
def unique (m : Module) (name : String) : Result Unit :=
  require (m.customs.countP (·.name == name) ≤ 1) s!"more than one {name} section"

/-- Whether the segment holds thread-local variables. LLVM 13 and older had no flag for it, so that the name must tell, as in `wasm-ld`. -/
def Segment.threadLocal (s : Segment) : Bool := s.flags.testBit 1 || s.name.startsWith ".tdata" || s.name.startsWith ".tbss"

/-- A segment with the flag WASM_SEG_FLAG_TLS if it holds thread-local variables. -/
def Segment.marked (s : Segment) : Segment := if s.threadLocal then { s with flags := s.flags ||| 2 } else s

/-- A symbol with the flag WASM_SYMBOL_TLS if it is a variable in a thread-local segment. -/
def Symbol.marked (segments : Array Segment) (s : Symbol) : Symbol :=
  match s.definition with
  | .data segment _ _ => if (segments[segment]?).any (·.threadLocal) then { s with flags := s.flags ||| 0x100 } else s
  | _ => s

/-- The file with both flags set wherever they belong, so that all else can go by them. -/
def ObjectFile.marked (file : ObjectFile) : ObjectFile :=
  { file with symbols := file.symbols.map (·.marked file.segments), segments := file.segments.map (·.marked) }

/-- Build an object file from its module. The result still needs `audit` and `marked`. -/
def decodeObject (path : String) (m : Module) (sections : Array Section) : Result ObjectFile := do
  unique m "linking"
  unique m "target_features"
  let some linking := m.customs.find? (·.name == "linking") | .error "not a relocatable file"
  let t := number m sections
  let parts ← label "linking" do
    let (version, start) ← index32 linking.data 0
    require (version == 2) s!"unsupported version {version}"
    let parts := (← frames.get (linking.data.extract start linking.data.size)).toList
    if let some id := repeated (parts.map (·.1)) ∅ then .error s!"repeated subsection {id}"
    if let some id := (parts.map (·.1)).find? (![5, 6, 7, 8, 9].contains ·) then .error s!"unknown subsection {id}"
    return parts
  let part {α} (id : UInt8) (absent : Array α) (g : Get α) : Result (Array α) :=
    match parts.lookup id with
    | some b => label s!"linking subsection {id}" (whole (vec g) b)
    | none => .ok absent
  -- LLVM 24 states the size of addresses here too.
  if let some b := parts.lookup 9 then label "linking subsection 9" do
    let arch ← whole name b
    let wide := m.memories.toList ++ m.imports.toList.filterMap fun i => match i.item with | .memory l => some l | _ => none
    require (arch == "wasm32" || arch == "wasm64") s!"unknown architecture {arch}"
    require (wide.all (·.wide == (arch == "wasm64"))) s!"{arch} does not match the memory"
  let relocs ← m.customs.foldlM (addRelocs t) {
    code := m.functions.map fun _ => #[], data := m.data.map fun _ => #[]
    custom := m.customs.map fun _ => #[] }
  let features := (← targetFeatures.among "target_features" m.customs).getD []
  require (repeated (features.map (·.2)) ∅).isNone "target_features: repeated feature"
  return {
    path, module := m
    symbols := ← part 8 #[] (symbolEntry t)
    segments := ← part 5 (m.data.map fun _ => { name := "", align := 0, flags := 0 }) segmentEntry
    code := relocs.code, data := relocs.data, custom := relocs.custom
    comdats := (← part 7 #[] (comdatEntry t)).toList
    inits := (← part 6 #[] (do return (← index32, ← index32))).toList
    features }

/-- The file as it is written, without the flags that `marked` adds. -/
def readWritten (path : String) (b : ByteArray) : Result ObjectFile := label path do
  let (m, sections) ← readLayout b
  let file ← decodeObject path m sections
  audit file
  return file

def readObject (path : String) (b : ByteArray) : Result ObjectFile := (·.marked) <$> readWritten path b

theorem readObject_ok {path : String} {b : ByteArray} {file : ObjectFile} : readObject path b = .ok file ↔ ∃ raw, readWritten path b = .ok raw ∧ file = raw.marked := by
  unfold readObject
  cases readWritten path b <;> simp [Functor.map, Except.map, eq_comm]

theorem Symbol.marked_same (segments : Array Segment) (s : Symbol) : (s.marked segments).kind = s.kind ∧ (s.marked segments).name = s.name ∧
    (s.marked segments).definition = s.definition ∧ (s.marked segments).import_ = s.import_ ∧ local_ (s.marked segments) = local_ s := by
  have low (n : Nat) : (n ||| 0x100) &&& 3 = n &&& 3 := by
    rw [Nat.and_or_distrib_right]; simp
  unfold Symbol.marked
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, by simp only [local_, low]⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem marked_wellFormed {file : ObjectFile} (h : WellFormed file) : WellFormed file.marked := by
  have same := Symbol.marked_same file.segments
  have ok (s : Symbol) (imported : Space → Nat) : symbolOk file.module imported (s.marked file.segments) = symbolOk file.module imported s := by
    unfold symbolOk; rw [(same s).1, (same s).2.2.1, (same s).2.2.2.1]
  have target (f : Fixup) (r : Rule) : targetOk file.marked f r = targetOk file f r := by
    unfold targetOk ObjectFile.marked
    cases f.target <;> simp [Option.any_map, (same _).1]
  have fields (size : Nat) (fs : List Fixup) : ∀ p, Fields file size p fs → Fields file.marked size p fs := by
    induction fs with
    | nil => exact fun _ _ => trivial
    | cons f fs ih =>
      rintro p ⟨r, known, start, inside, good, rest⟩
      exact ⟨r, known, start, inside, (target f r).trans good, ih _ rest⟩
  exact {
    symbols := fun s mem => by
      obtain ⟨s, there, rfl⟩ := Array.mem_map.1 mem
      exact (ok s _).trans (h.symbols s there)
    names := by
      have e : ((file.marked.symbols.toList.filter (!local_ ·)).map (·.name)) = (file.symbols.toList.filter (!local_ ·)).map (·.name) := by
        simp [ObjectFile.marked, List.filter_map, Function.comp_def, (same _).2.1, (same _).2.2.2.2]
      exact e ▸ h.names
    tables := by
      have e : tablesOk file.marked = tablesOk file := by
        simp [tablesOk, ObjectFile.marked, (same _).1, (same _).2.2.1, (same _).2.2.2.1]
      exact e.trans h.tables
    segments := (Array.size_map ..).trans h.segments
    code := h.code
    data := h.data
    custom := h.custom
    codeFields := fun x mem => fields _ _ _ (h.codeFields x mem)
    dataFields := fun x mem => fields _ _ _ (h.dataFields x mem)
    customFields := fun x mem => fields _ _ _ (h.customFields x mem)
    parts := h.parts
    groups := h.groups
    inits := fun x mem => by
      have good := h.inits x mem
      simpa [ObjectFile.marked, Option.any_map, (same _).1] using good }

theorem readWritten_wellFormed {path : String} {b : ByteArray} {file : ObjectFile}
    (h : readWritten path b = .ok file) : WellFormed file := by
  have h := label_ok h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, audited, h⟩ := bind_ok.1 h
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
  exact h ▸ audit_ok audited

theorem readObject_wellFormed {path : String} {b : ByteArray} {file : ObjectFile}
    (h : readObject path b = .ok file) : WellFormed file := by
  obtain ⟨raw, written, rfl⟩ := readObject_ok.1 h
  exact marked_wellFormed (readWritten_wellFormed written)

end WasmLink
