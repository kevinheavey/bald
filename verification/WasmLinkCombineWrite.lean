import WasmLinkCombine
import WasmLinkObject
import WasmLinkFinish

/-! Link with `-r`: number the parts of all inputs, write them as one object
file, then read that file again and check it against the inputs. Each field holds what
its relocation gives in the file's own numbers, as in Clang's files. -/
namespace WasmLink.Meaning
open CoreLink Tables

/-- What symbols of the combined file stand for. Input symbols with the same key share one. -/
inductive Key where
  | own (r : Row)
  | missing (kind : SymbolKind) (name : String)
  | trap (name : String) (type : FuncType)
  deriving DecidableEq, Repr, Inhabited

deriving instance Hashable for SymbolKind
deriving instance Hashable for Key

/-- The symbols of the combined file, and which input symbols they stand for. -/
structure Symbols where
  keys : Array Key := #[]
  numbers : Std.HashMap Key Nat := {}
  /-- For each key, an input symbol to take flags from and one to take the import from. -/
  flags : Array Row := #[]
  imports : Array Row := #[]

def Link.keyed (l : Link) (mv : Moves) : Result (Moves × Symbols) := do
  let mut found : Symbols := {}
  let mut symbols := mv.symbols
  let calls := l.files.map called
  for r in l.rows do
    let s ← must (l.symbol? r) "no such symbol"
    if !l.needs mv r s then continue
    let key := match l.sense r with
      | .own c => .own c
      | .trap t => .trap s.name t
      | _ => .missing s.kind s.name
    match found.numbers[key]? with
    | none =>
      symbols := symbols.insert r found.keys.size
      found := ⟨found.keys.push key, found.numbers.insert key found.keys.size, found.flags.push r, found.imports.push r⟩
    | some j =>
      symbols := symbols.insert r j
      let weak (r : Row) := (l.symbol? r).any Symbol.weak
      if weak found.flags[j]! ∧ !Symbol.weak s then found := {found with flags := found.flags.set! j r}
      -- A file that calls a function knows its type.
      let calls (r : Row) := calls[r.1]!.contains r.2
      if !calls found.imports[j]! ∧ calls r then found := {found with imports := found.imports.set! j r}
  return ({mv with symbols, origins := found.flags}, found)

/-- The symbols whose relocations in code and data satisfy a test, without repeats. -/
def Link.targets (l : Link) (mv : Moves) (test : Fixup → Bool) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out := #[]
  for f in l.listed do
    let o := l.files[f]!
    let add (part : Nat → WasmLink.Part) (first : Nat) (all : Array (Array Fixup)) :=
      (all.toList.zipIdx.filter fun x => l.keeps f (part (first+x.2))).flatMap (·.1.toList)
    for fx in add .func (importsOf o.module isFunc).size o.code ++ add .data 0 o.data do
      if let .symbol i := fx.target then if test fx then if let some j := mv.symbols[(f, i)]? then
        if !seen.contains j then
          seen := seen.insert j
          out := out.push j
  return out

def isRole (roles : List Role) (fx : Fixup) : Bool := (field? fx.kind).any fun x => roles.contains x.2

/-- What the fields of the combined file are filled in with. -/
structure Numbers where
  module : Module
  symbols : Array Symbol
  /-- The entry of each function in the table. -/
  slots : Std.HashMap Nat Nat
  /-- The global that holds the address of a function or data symbol. -/
  globals : Std.HashMap Nat Nat
  /-- The address of each segment. -/
  addresses : Array Nat
  /-- The place of each function that is not imported in the code section. -/
  bodies : Array Nat := #[]

/-- The number of a relocation's target, before it is cut to the size of the field. -/
def Numbers.value (n : Numbers) (r : Rule) (fx : Fixup) : Result Int := do
  let j ← match fx.target with
    | .type m => return m
    | .symbol j => pure j
  let s ← must n.symbols[j]? "no such symbol"
  let index : Nat := match s.definition, s.import_ with
    | .index i, _ => i
    | _, some i => n.module.importIndex i
    | _, _ => 0
  let address := match s.definition with
    | .data segment offset _ => n.addresses.getD segment 0+offset
    | .absolute a _ => a
    | _ => 0
  match r.value with
  | .index =>
    if r.accepts (some .global) ∧ s.kind ≠ .global then return ← must n.globals[j]? "no global holds an address"
    else return index
  | .slot | .slotFromBase => return ← must n.slots[index]? "a function has no table entry"
  | .address | .addressFromBase | .threadOffset | .distance => return address+fx.addend
  | .position =>
    let start := if s.kind = .func then
        let imported := (importsOf n.module isFunc).size
        if index < imported then 0 else n.bodies.getD (index-imported) 0
      else 0
    return start+fx.addend

/-- The contents of a part of file `f` with their fields filled in, and their relocations in
the combined file. -/
def Link.carry (l : Link) (mv : Moves) (n : Numbers) (types : Std.HashMap FuncType Nat) (f start : Nat)
    (section_ : Option String) (b : ByteArray) (fixups : Array Fixup) : Result (ByteArray × Array Fixup) := do
  let file ← must l.files[f]? "no such file"
  let mut fields := []
  let mut outs := #[]
  for fx in fixups do
    let r ← must (rule fx.kind) s!"unsupported relocation type {fx.kind}"
    let moved ← match fx.target with
      | .type t => do
        let type ← must (typeAt file.module t) s!"unsupported type {t}"
        pure (some {fx with offset := fx.offset+start, target := .type (← must types[type]? "no such type")})
      | .symbol i => pure (mv.symbols[(f, i)]?.map fun j =>
          {fx with offset := fx.offset+start, target := .symbol j, addend := fx.addend+l.shift mv (f, i)})
    match moved with
    | some gx =>
      outs := outs.push gx
      fields := (fx.offset, ⟨(r.field.encode (← n.value r gx)).toArray⟩) :: fields
    | none =>
      let s := match fx.target with
        | .symbol i => l.symbol? (f, i)
        | _ => none
      let name := (s.map (·.name)).getD ""
      let section_ ← must section_ s!"{file.path}: {name} is in a discarded group"
      let q : Request := {kind := fx.kind, target := s.map (·.kind), addend := fx.addend, found := .dropped, custom := some section_}
      fields := (fx.offset, ⟨(← q.fill).toArray⟩) :: fields
  return (← Patch.puts b fields.reverse, outs)

/-- The features that the inputs use, and those that they rule out. -/
def Link.keptFeatures (l : Link) (s : Settings) : List (Char × String) :=
  let used := (l.features s).1
  let not := l.files.toList.flatMap fun o => o.features.filterMap fun (c, n) => if c = '-' ∧ !used.contains n then some n else none
  used.map ('+', ·) ++ not.eraseDups.map ('-', ·)

/-- One object file with all that the inputs hold, and where it all went. -/
def Link.combine (l : Link) (s : Settings) : Result (ObjectFile × Moves) := do
  let joins := l.bundles s.strip
  let customs := joins.zipIdx.foldl (fun m (j, k) => j.parts.foldl (fun m x => m.insert (x.file, x.custom) (k, x.start)) m) {}
  let (mv, keys) ← l.keyed {customs}

  let mut interned : Interned := {}
  for o in l.files do for t in [0:o.module.types.size] do
    if let some t := typeAt o.module t then interned := (intern interned t).1
  let traps := keys.keys.filterMap fun | .trap _ t => some t | _ => none
  for t in traps do interned := (intern interned t).1
  let types := interned.index
  let typeNumber (t : FuncType) : Result Nat := must types[t]? "no such type"

  -- Imports: memory, the table of functions, then what is missing.
  let addressed := l.targets mv (isRole [.slot, .slotFromBase])
  let pointed := (l.targets mv (isRole [.global])).filter fun j => match keys.keys[j]! with
    | .own c => ((l.symbol? c).map (·.kind)) != some .global
    | .missing k _ => k != .global
    | .trap .. => true
  let hasTable := !addressed.isEmpty || keys.numbers.contains (.missing .table tableName) ||
    l.files.any fun o => o.module.imports.any fun i => isTable i.item
  let wide := l.options.wide
  let wideTable := l.wideTable l.everything.toArray
  let mut imports : Array Import := #[⟨"env", "__linear_memory", .memory ⟨0, none, false, wide, none⟩⟩]
  if hasTable then imports := imports.push ⟨"env", tableName, .table ⟨nullableFunctionType, ⟨0, none, false, wideTable, none⟩⟩⟩
  let mut importOf : Std.HashMap Nat Nat := {}
  for (key, j) in keys.keys.zipIdx do
    if let .missing kind name := key then
      if kind = .data then continue
      if kind = .table ∧ name = tableName then
        importOf := importOf.insert j 1
        continue
      let r := keys.imports[j]!
      let file := l.files[r.1]!
      let i ← must ((l.symbol? r).bind (ObjectFile.import? file)) s!"{file.path}: {name} has no import"
      let item ← match i.item with
        | .func t => do pure (.func (← typeNumber (← must (typeAt file.module t) s!"{file.path}: {name} has an unsupported type")))
        | .tag t => do pure (.tag (← typeNumber (← must (typeAt file.module t) s!"{file.path}: {name} has an unsupported type")))
        | item => pure item
      importOf := importOf.insert j imports.size
      imports := imports.push {i with item}
  let mut globals : Std.HashMap Nat Nat := {}
  for j in pointed do
    let (kind, name) ← match keys.keys[j]! with
      | .own c => do let s ← must (l.symbol? c) "no such symbol"; pure (s.kind, s.name)
      | .missing k n => pure (k, n)
      | .trap n _ => pure (.func, n)
    globals := globals.insert j ((imports.filter (isGlobal ·.item)).size)
    imports := imports.push ⟨if kind = .func then "GOT.func" else "GOT.mem", name, .global ⟨if wide then .i64 else .i32, true⟩⟩

  -- A number for everything.
  let first (test : External → Bool) := (imports.filter (test ·.item)).size
  let all := l.everything.toArray
  let shelf (n : Nat) := all.filter (·.shelf = n)
  let functions := shelf 0
  let place := [(0, first isFunc), (1, 0), (2, first isGlobal), (3, first isTable), (4, first isTag)].foldl
    (fun m (n, first) => (shelf n).zipIdx.foldl (fun m (t, i) => m.insert t (first+i)) m) {}
  let mv := {mv with place}
  let mut stubs := first isFunc+functions.size
  let mut symbols := #[]
  for (key, j) in keys.keys.zipIdx do
    match key with
    | .own c =>
      let d ← must (l.symbol? c) "no such symbol"
      symbols := symbols.push {d with definition := ← must (mv.definition c.1 d.kind d.definition) s!"{d.name} has no usable definition"}
    | .missing kind name =>
      let s ← must (l.symbol? keys.flags[j]!) "no such symbol"
      symbols := symbols.push {name, kind, definition := .undefined, import_ := importOf[j]?, flags := s.flags}
    | .trap name _ =>
      symbols := symbols.push {name := "signature_mismatch:" ++ name, kind := .func, definition := .index stubs, import_ := none, flags := 2}
      stubs := stubs+1

  let indexOf (j : Nat) : Nat := match symbols[j]!.definition with
    | .index i => i
    | _ => ({imports : Module}).importIndex ((importOf[j]?).getD 0)
  let entries := addressed.map indexOf
  if hasTable then imports := imports.modify 1 fun i =>
    {i with item := .table ⟨nullableFunctionType, ⟨entries.size+1, none, false, wideTable, none⟩⟩}
  let mut addresses := #[]
  let mut segments := #[]
  let mut stop := 0
  for t in shelf 1 do if let .data f i _ := t then
    let (info, b, _) ← must (l.segment? f i) "no such segment"
    let start := (stop+2^info.align-1)/2^info.align*2^info.align
    addresses := addresses.push start
    segments := segments.push info
    stop := start+b.size
  imports := imports.modify 0 fun i => {i with item := .memory ⟨(stop+pageSize-1)/pageSize, none, false, wide, none⟩}

  let mut module : Module := {
    types := interned.types, imports
    elements := if entries.isEmpty then #[] else #[⟨.active 0 (constant wideTable 1), functionType, entries.map functionRef⟩]
    exports := (l.movedExports mv).toArray }
  let n : Numbers := {module, symbols, globals, addresses, slots := entries.zipIdx.foldl (fun m (i, k) => m.insertIfNew i (k+1)) {}}

  let mut code := #[]
  for t in functions do if let .func f i := t then
    let o := l.files[f]!
    let g ← must (defined? o.module isFunc o.module.functions i) "no such function"
    let type ← must (typeAt o.module g.type) s!"{o.path}: function {i} has an unsupported type"
    let (body, fixups) ← l.carry mv n types f 0 none g.body ((defined? o.module isFunc o.code i).getD #[])
    module := {module with functions := module.functions.push ⟨← typeNumber type, body⟩}
    code := code.push fixups
  for t in traps do
    module := {module with functions := module.functions.push ⟨← typeNumber t, codeOf [.unreachable]⟩}
    code := code.push #[]
  let mut data := #[]
  for (t, k) in (shelf 1).zipIdx do if let .data f i _ := t then
    let (_, b, fixups) ← must (l.segment? f i) "no such segment"
    let (b, fixups) ← l.carry mv n types f 0 none b fixups.toArray
    module := {module with data := module.data.push ⟨.active 0 (constant wide addresses[k]!), b⟩}
    data := data.push fixups
  for t in all do
    let get (f : Nat) := must l.files[f]? "no such file"
    match t with
    | .global f i =>
      let o ← get f
      module := {module with globals := module.globals.push (← must (defined? o.module isGlobal o.module.globals i) "no such global")}
    | .table f i =>
      let o ← get f
      module := {module with tables := module.tables.push (← must (defined? o.module isTable o.module.tables i) "no such table")}
    | .tag f i =>
      let o ← get f
      let type ← must ((defined? o.module isTag o.module.tags i).bind (typeAt o.module)) "unsupported type of a tag"
      module := {module with tags := module.tags.push (← typeNumber type)}
    | _ => pure ()

  let n := {n with bodies := bodyStarts (module.functions.map (·.body))}
  let mut custom := #[]
  for j in joins do
    let mut out := ByteArray.empty
    let mut outs := #[]
    for x in j.parts do
      let (c, fixups) ← must (l.custom? x.file x.custom) "no such section"
      let (b, fixups) ← label s!"{l.files[x.file]!.path}, {c.name}" (l.carry mv n types x.file x.start (some c.name) c.data fixups.toArray)
      out := out ++ ⟨Array.replicate (x.start-out.size) 0⟩ ++ b
      outs := outs ++ fixups
    module := {module with customs := module.customs.push ⟨j.name, out⟩}
    custom := custom.push outs
  return ({
    path := s.output, module, symbols, segments, code, data, custom
    comdats := l.movedComdats mv, inits := l.movedInits mv
    features := if s.strip = .all then [] else l.keptFeatures s }, mv)

/-- Options that do not go with `-r`. An object file has no place for what they ask. -/
def Settings.refuseRelocatable (s : Settings) : Result Unit := do
  for name in ["e", "entry", "u", "undefined", "gc-sections", "shared-memory", "global-base", "export-table",
      "growable-table", "compress-relocations", "wrap"] do
    require (!s.given.contains name) s!"-r and {if name.length = 1 then "-" else "--"}{name} may not be used together"

/-- Sections of the linker's own, before the build ID. -/
def Link.credits (l : Link) (s : Settings) (o : ObjectFile) : Result (Array Custom) := do
  let mut out := #[]
  let tools ← l.producers
  if !tools.isEmpty ∧ (s.strip ≠ .all ∨ s.keepSections.contains "producers") then
    out := out.push (← Tables.producers.custom "producers" tools)
  if !o.features.isEmpty then out := out.push (← targetFeatures.custom "target_features" o.features)
  return out

/-- The combined file `b` is an object file with all that the inputs hold. A later link reads
it like any other. -/
structure SoundObject (s : Settings) (l : Link) (b : ByteArray) : Prop where
  valid : ∃ m, Tables.decode b = .ok m ∧ ∃ c, counted b = .ok c ∧ Valid m c
  combined : ∃ o mv, readObject s.output b = .ok o ∧ WellFormed o ∧ Combined l s.strip o mv

/-- Join object files, and give warnings. -/
def combine (s : Settings) (inputs : List Input) : Result (ByteArray × List String) := do
  Settings.refuseRelocatable s
  let _ ← s.memoryLimits 0
  let l ← resolve {s.options with entry := none} inputs
  for name in s.options.exports do require (l.chosen.contains name) s!"symbol exported via --export not found: {name}"
  require l.wrongWidth.isNone (l.wrongWidth.getD "")
  let (_, errors) := l.features s
  require errors.isEmpty ("\n".intercalate errors)
  let warnings := l.mismatches
  require (!s.fatalWarnings || warnings.isEmpty) ("\n".intercalate warnings)
  let (o, mv) ← l.combine s
  let more ← l.credits s o
  let b ← writeObject o (more ++ (← s.buildIdSection (writeObject o more)))
  label "the finished file is wrong" do
    checkFile b
    let o ← readObject s.output b
    let _ ← l.prove s.strip o mv
  return (b, warnings)

/-- Every object file that the linker writes passed its own check. -/
theorem combine_sound {s : Settings} {inputs : List Input} {b : ByteArray} {warnings : List String}
    (h : combine s inputs = .ok (b, warnings)) :
    ∃ l, resolve {s.options with entry := none} inputs = .ok l ∧ SoundObject s l b := by
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨l, hl, h⟩ := bind_ok.mp h
  refine ⟨l, hl, ?_⟩
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨_, mv⟩, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨b', _, h⟩ := bind_ok.mp h
  obtain ⟨_, checked, h⟩ := bind_ok.mp h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, _⟩ := h
  obtain ⟨_, valid, h⟩ := bind_ok.mp (label_ok checked)
  obtain ⟨o, read, h⟩ := bind_ok.mp h
  obtain ⟨⟨combined⟩, _, _⟩ := bind_ok.mp h
  exact ⟨checkFile_exact.mp valid, o, mv, read, readObject_wellFormed read, combined⟩

end WasmLink.Meaning
