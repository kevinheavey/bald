import SystemLink
import LinkIdenticalFiles

/-! Symbols, debug information and the other output options of a system link.
The [finishing stage](LinkFinish.lean) is the one of the other commands. It
needs the original objects and the address of each section that was placed. -/
namespace SystemLink.Finish
open LinkEdit (Symbol)
open LinkFinish (Record)

def raw (s : String) : ByteArray := ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩

/-- Storage of tentative definitions lies in a file without contents. -/
def made (f : ObjectFile) : Bool := f.bytes.isEmpty

def records (x : Image) : List Record :=
  let slots := x.plan.atoms.zipIdx.foldl (init := (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (List (Nat × Nat))))
    fun acc (a,i) => acc.insert a.file ((a.data.index,x.layout.atoms[i]!)::acc.getD a.file [])
  x.plan.link.source.files.toList.zipIdx.filterMap fun (f,i) =>
    if made f then none else some {
      name := f.path, file := f.bytes, sections := slots.getD i []
      moved := fun s off => ((f.cuts[s]?).map (shift · off)).getD off}

def versioned (row : Row) : ByteArray :=
  raw (row.name ++ row.version.elim "" fun (_,v) => "@" ++ v)

/-- Symbols without a definition in an input section. -/
def storage (x : Image) : List Symbol :=
  let r := x.plan.link.source
  let commons := r.files.toList.zipIdx.flatMap fun (f,i) =>
    if !made f then [] else f.symbols.toList.filterMap fun s =>
      match s.location with
      | .inside n => (x.layout.located[(i,n)]?).map fun a => {name := raw s.name, info := 16+s.kind, sect := 0, value := a+s.value, size := s.size}
      | _ => none
  let copies := x.tables.rows.toList.filterMap fun row =>
    match row.source with
    | .copy n => some {name := versioned row, info := row.binding*16+row.kind, sect := 0, other := row.visibility, value := x.copyAddr n, size := row.size}
    | _ => none
  let edges := r.globals.toList.filterMap fun g => match g.owner with
    | .layout moves =>
      -- A name of the script is published even if no object uses it.
      if g.regular || x.layout.defined.contains g.name then
        some {name := raw g.name, info := 16, sect := if moves then 0 else LinkEdit.absolute, other := g.visibility
              value := x.boundary g.name}
      else none
    | _ => none
  let assigned := x.plan.options.definitions.filterMap fun d => do
    let k ← r.index[d.name]?
    guard (d.target.isSome || x.plan.place k != .missing)
    return {name := raw d.name, info := 16+x.plan.kind k%16, sect := if d.target.isNone then LinkEdit.absolute else 0,
            value := x.defined k, size := x.size k}
  commons ++ copies ++ edges ++ assigned

/-- References that the loader resolves, with their versions. -/
def imports (x : Image) : List Symbol :=
  let copied := x.tables.rows.toList.filterMap fun row => match row.source with | .copy _ => some row.name | _ => none
  let copied := Std.HashSet.ofList copied
  let known := x.tables.rows.foldl (init := (Std.HashMap.emptyWithCapacity : Std.HashMap Nat Row)) fun m row =>
    match row.source with | .key k => m.insert k row | _ => m
  x.plan.link.source.globals.toList.zipIdx.filterMap fun (g,k) =>
    let version := (known[k]?.bind (·.version)).elim "" fun (_,v) => "@" ++ v
    let undefined := match x.plan.place k with | .shared .. | .missing => true | _ => false
    if undefined && g.regular && !copied.contains g.name then
      let name := (splitVersion g.name).1 ++ version
      some {name := raw name, info := (if g.firm then 16 else 32)+x.plan.kind k, sect := 0}
    else none

/-- Relocations of a reversed constructor table no longer match the input. -/
def supported (x : Image) (o : LinkFinish.Options) : Result Unit :=
  require (!(o.emitRelocs && x.plan.atoms.any fun a => backwards a.data))
    "--emit-relocs is unsupported with .ctors or .dtors sections"

/-- Give unloaded sections the names of a script, and leave out those that it
discards. -/
def sorted (x : Image) (l : LinkFinish.Linked) : LinkFinish.Linked :=
  match x.plan.options.script with
  | none => l
  | some s =>
    let table := Scripted.Table.make s (l.units.toList.map (·.name)) <|
      l.units.toList.flatMap fun u => u.object.sections.toList.map fun c => spell c.name
    {l with units := l.units.mapIdx fun i u =>
      {u with object := {u.object with sections := u.object.sections.map fun c =>
        if c.flags &&& 2 != 0 then c else
        let name := table.destination i (spell c.name)
        if name == "/DISCARD/" then {c with kind := 0, flags := 0x80000000, size := 0, data := .empty, relocs := #[]}
        else {c with name := raw name}}}}

/-- Names that a version script hides look like hidden ones of the object. -/
def conceal (x : Image) (symbols : Array Symbol) : Array Symbol :=
  let hidden := Std.HashSet.ofList ((x.plan.link.source.globals.toList.filter (·.visibility == 2)).map (·.name))
  symbols.map fun s =>
    let name := spell s.name
    if !s.isLocal && s.sect != 0 && hidden.contains ((definedNames name).headD name) then {s with other := s.other-s.other%4+2} else s

/-- Objects for RISC-V and LoongArch keep every label, because the linker can
move code. GNU ld drops these labels unless it is told to keep them. -/
def settle (o : LinkFinish.Options) (x : Image) : LinkFinish.Options :=
  if o.discard == .merged && (x.machine == .riscv || x.machine == .loongarch) then {o with discard := .temporaries} else o

/-- GNU ld also reports a name that only unloaded sections use, such as debug information. LLD puts zero there. A discarded copy of a group doesn't
count. With section collection, GNU ld only keeps debug information among the sections that have relocations. -/
def answered (o : LinkFinish.Options) (x : Image) (l : LinkFinish.Linked) : Result Unit := do
  if x.plan.options.lazy then return
  let missing := Std.HashSet.ofList <| x.plan.link.source.globals.toList.zipIdx.filterMap fun (g,k) => if x.plan.lacks k then some (raw g.name) else none
  if missing.isEmpty then return
  let dead := LinkFinish.duplicates l.units
  for (u,i) in l.units.toList.zipIdx do
    for (s,j) in u.object.sections.toList.zipIdx do
      if LinkFinish.carried (o.strip != .nothing) s && !dead.contains (i,j) && (!x.plan.options.gc || LinkFinish.isDebug s.name) then
        for r in s.relocs do
          if let some y := u.object.symbols[r.sym]? then
            require (y.isLocal || y.sect != 0 || !missing.contains y.name) s!"{u.name}: undefined reference to `{spell y.name}'"

def stage (o : LinkFinish.Options) (x : Image) : LinkFinish.Stage where
  options := settle o x
  linked y := do
    supported x o
    let (l,symbols) ← LinkFinish.recorded y (records x) (storage x) (imports x) o.discard
    let l := sorted x l
    answered o x l
    return (l,conceal x symbols)
  idle := false

/-! ## Before the link -/

/-- The first section `.exports` of an object, which `--version-exports-section` reads. GNU ld looks at no other. -/
def exportsAt (o : ObjectFile) : Option Nat := o.sections.findIdx? (·.name == ".exports")

/-- Mark this section as one to leave out. -/
def withoutExports (o : ObjectFile) (b : ByteArray) : ByteArray :=
  match exportsAt o with
  | none => b
  | some i =>
    let f := o.machine.format
    let head := f.sections b + f.section_*i
    LinkFinish.patch b (head+8) f.word ((f.readSection b i head).flags ||| 0x80000000) f

/-- The patterns in it, each of which ends with a zero byte. -/
def exportPatterns (o : ObjectFile) : List (List Nat) :=
  match exportsAt o with
  | none => []
  | some i =>
    let f := o.machine.format
    let s := f.readSection o.bytes i (f.sections o.bytes + f.section_*i)
    if s.kind == 8 then [] else
      (((o.bytes.extract s.start (s.start+s.size)).toList.map UInt8.toNat).splitOn 0).filter (!·.isEmpty)

/-- For `--version-exports-section`: the version script with one more version, which has the names of these patterns.
All other names are local. An empty version only selects names. -/
def exporting (s : VersionScript) (version : String) (patterns : List (List Nat)) : Result VersionScript := do
  let v := letters version
  if v.isEmpty then
    require (!s.active) "the empty version of --version-exports-section cannot be combined with a version script"
  else
    require (LinkReference.Dynamic.versionNameOk v) s!"invalid version for --version-exports-section: {version}"
    require (!s.nodes.any (·.name == v)) s!"--version-exports-section repeats version {version}"
    require (!s.rules.any (·.version.isEmpty)) "--version-exports-section cannot be combined with a version script without versions"
  let rules ← patterns.mapM fun p => do return ⟨v,false,← LinkReference.Dynamic.VersionPattern.parse false false p⟩
  return {s with
    active := true
    nodes := s.nodes ++ if v.isEmpty then [] else [⟨v,[],false⟩]
    rules := s.rules ++ rules ++ [⟨v,true,.glob [.star]⟩]}

/-- An object without the parts that nothing loads, but still with its ELF header. The sections and symbols have
been read. -/
def slim (f : LinkFinish.Options) (o : ObjectFile) : ObjectFile :=
  if f.loadedOnly && f.exports.isNone then {o with bytes := o.bytes.extract 0 64} else o

/-- LLD gives an undefined `__wrap_foo` the binding that `foo` had, whatever the references in this file are. -/
def bound (f : LinkFinish.Options) (o : ObjectFile) : ObjectFile :=
  if f.wrapBinds.isEmpty then o else {o with symbols := o.symbols.map fun s =>
    if s.binding == 0 || s.location != .undefined then s else match f.wrapBinds.lookup (raw s.name) with
      | some strong => {s with binding := if strong then 1 else 2}
      | none => s}

/-- Apply the options that change the names of an input. -/
def edit (f : LinkFinish.Options) (o : Options) (name : String) (hide : Bool) (b : ByteArray) : Result ObjectFile := do
  let changed ← if f.wrap.isEmpty then pure none else LinkFinish.Options.plain {f with wrapOwn := o.lazy} name false b
  let b := changed.getD b
  let b ← if f.exports.isNone then pure b else (withoutExports · b) <$> ObjectFile.read name b
  (fun x => {x with withheld := hide}) <$> slim f <$> bound f <$> Resolved.plain o <$> ObjectFile.read name b

/-- The name that GNU ld looks for in place of this one with `--wrap`, for a library or for the target of `--defsym`.
LLD changes only the references of objects. -/
def wrapped (f : LinkFinish.Options) (lld : Bool) (name : String) : String :=
  if lld || f.wrap.isEmpty then name else spell (LinkEdit.wrapped f.wrap (raw name))

/-- Apply them to a library. -/
def library (f : LinkFinish.Options) (lld : Bool) (l : SharedFile) : SharedFile :=
  if f.wrap.isEmpty then l else
    {l with symbols := l.symbols.map fun s => if s.defined then s else {s with name := wrapped f lld s.name}}

/-- Put the selected files in place of the inputs, in their folded form. The
libraries that the first pass kept come after them, because definitions in
objects win. A symbol which another module can see keeps its own address. -/
def fold (f : LinkFinish.Options) (all : Bool) (o : Options) (inputs : List Input) :
    Result (List Input × String) := do
  let r := (← select o inputs).surround o.lazy inputs
  let visible := (exportable o (Linkage.make r)).map fun k => raw r.globals[k]!.name
  let visible := visible ++ o.definitions.flatMap fun d => (d.name::d.target.toList).map raw
  let names := r.files.foldl (fun m f => m.insert f.bytes f.path) (Std.HashMap.emptyWithCapacity : Std.HashMap ByteArray String)
  let (folded,report) ← LinkIdentical.link f all false visible (names.getD · "input") (r.files.toList.map (·.bytes))
  let objects ← folded.toList.mapM fun (name,b) => (.object ∘ Resolved.plain o) <$> ObjectFile.read name b
  return (objects ++ r.libraries.toList.map (.shared · false) ++ r.outside.map .behind,report)

end SystemLink.Finish
