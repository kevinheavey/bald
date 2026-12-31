import SystemLinkAudit
import SystemLinkEdit
import SystemLinkPowerSave
import SystemLinkAdjust
import SystemLinkLazy

/-! The whole link of already opened inputs. -/
namespace SystemLink
open Std

/-- An executable has no function `__tls_get_addr`, although some code calls it. Only programs without a C library do that. -/
def Linkage.sheds (l : Linkage) (o : Options) : Bool :=
  o.kind != .shared && !o.alone && (l.source.index["__tls_get_addr"]?).any (l.place · == .missing)

/-- Fit the instructions of a section to where its symbols are. Only its bytes
and relocations change. -/
def edit (o : Options) (l : Linkage) (a : Atom) : Result Atom := do
  let file := l.source.files[a.file]!
  let plan : Plan := {options := o, link := l, atoms := #[]}
  let target := fun i =>
    let k := l.key a.file i
    let near := match l.place k with
      | .inside .. | .layout true => true
      | _ => false
    let entry := plan.dynamic k || plan.indirect k
    let arm : Arm.Target := ⟨if entry then some false else match l.definition k with
      | some (_,s) => if s.kind == 2 then some (s.value%2 == 1) else none
      | none => none,entry⟩
    ({name := file.symbols[i]!.name, near, leaves := plan.dynamic k || Thunk.forgets file.symbols[i]!.other, arm} : Edit.Target)
  let new ← (Edit.run o.machine o.alone (o.kind == .shared) o.kind.pic (l.sheds o) a.data target).mapError fun e => s!"{file.path}: {e}"
  return {a with data := {a.data with data := new.data, relocs := new.relocs}}

/-- Names that the command itself refers to. -/
def roots (o : Options) : List String :=
  (if o.kind == .shared then o.entry.toList.filter fun _ => o.needsEntry else [o.entry.getD "_start"]) ++ o.undefined ++
    o.definitions.filterMap (·.target)

/-- What the options ask of the choice of files. -/
def request (o : Options) : Request := {
  machine := o.machine, roots := roots o ++ o.pulled, early := if o.lazy then o.undefined else [], source := o.script, defined := o.definitions.map (·.name), multiple := o.multiple, lld := o.lazy
  form := {shared := o.kind == .shared, pic := o.kind.pic, static := o.static, rel := o.machine matches .i386 | .arm}, gc := o.gc}

/-- The same request, with or without the option that the first of several definitions counts. -/
def asking (o : Options) (multiple : Bool) : Request := {request o with multiple}

/-- Choose the files and definitions of the link, and the PROVIDE
assignments of a script that it uses. -/
def attempt (o : Options) (q : Request) (inputs : List Input) : Result (Resolved × Option Scripted.Source) :=
  if o.lazy then Lazy.run q inputs else Resolved.run q inputs

/-- The same, but two definitions of a name do not matter if both are the same number (`v=5`). The first one counts then, as with
`--allow-multiple-definition`. -/
def resolve (o : Options) (inputs : List Input) : Result (Resolved × Option Scripted.Source) :=
  match attempt o (request o) inputs with
  | .ok r => .ok r
  | .error e =>
    if !o.multiple && (if o.lazy then Lazy.harmless (request o) inputs else (request o).harmless inputs) then
      match attempt o (asking o true) inputs with
      | .ok r => .ok r
      | .error _ => .error e
    else .error e

/-- No name has two definitions in GNU ld's order of search, not even as the same number. -/
def single (o : Options) (inputs : List Input) : Bool := (request o).choose inputs matches .ok _

/-- The inputs of a link, with what the machine adds. -/
def supplied (o : Options) (inputs : List Input) : List Input :=
  if o.machine == .power then inputs ++ [PowerSave.library] else inputs

def select (o : Options) (inputs : List Input) : Result Resolved := (·.1) <$> resolve o inputs

/-- What a script does to sections before anything has an address. It can
discard them, keep them from section collection or drop their contents. -/
structure Fate where
  options : Options
  link : Linkage
  table : Option Scripted.Table := none

def Fate.make (o : Options) (l : Linkage) : Fate := Id.run do
  let some s := o.script | return ⟨o,l,none⟩
  let mut r := l.source
  let table := Scripted.tableOf s r.files [propertyName,".note.gnu.build-id",".eh_frame_hdr"]
  let gone := table.discards table.linker
  for f in [:r.files.size] do
    let mut out := r.dropped[f]!
    for c in r.files[f]!.sections do
      let (file,name) := Scripted.nameOf r.files f c
      if table.discards file name || (o.orphans == .discard && c.alloc && (table.slots file name).isEmpty) then
        out := out.insert c.index
    r := {r with dropped := r.dropped.set! f out}
  let forced := if gone propertyName then 0 else o.forced
  if gone propertyName then r := {r with files := r.files.map fun f => {f with features := 0, markers := []}}
  let o := {o with forced, buildId := if gone ".note.gnu.build-id" then none else o.buildId, frameHeader := o.frameHeader && !gone ".eh_frame_hdr"}
  return ⟨o,{l with source := r},table⟩

/-- Fit a section to its output. Old constructor tables turn around in an
array, and NOLOAD memory has no contents. -/
def Fate.adapt (x : Fate) (a : Atom) : Result Atom := do
  let c := a.data
  let files := x.link.source.files
  let (output,storage) := match x.table with
    | none => (outputName c.name,Scripted.Storage.ordinary)
    | some t =>
      let (file,name) := Scripted.nameOf files a.file c
      (t.destination file name,((t.slots file name).head?.map fun s => (t.output s).storage).getD .ordinary)
  if storage == .reserved && !c.zero && c.size != 0 then
    require (c.relocs.isEmpty && c.data.data.all (· == 0))
      s!"{files[a.file]!.path}: section {c.name} has contents, but {output} is a NOLOAD section"
    return {a with data := {c with kind := 8, data := .empty}}
  if backwards c && [".init_array",".fini_array"].contains output then return {a with data := reversed c x.options.machine.word}
  return a

/-- Whether a library refers to the limits of the sections with this name. -/
def Resolved.walked (r : Resolved) (section_ : String) : Bool :=
  Resolved.identifier section_ && r.libraries.any fun l => l.symbols.any fun s => !s.defined && Live.Graph.bounds s.name == some section_

/-- Whether a script keeps the section, or GNU ld does so because a library walks over the sections of this name. -/
def Fate.keeps (x : Fate) (file : Nat) (c : Contribution) : Bool :=
  !x.options.lazy && x.link.source.walked c.name || x.table.any fun t =>
    let (file,name) := Scripted.nameOf x.link.source.files file c
    t.keeps file name

/-- The definitions that no visibility hides from other modules. -/
def Linkage.visible (l : Linkage) : List Key :=
  (List.range l.source.globals.size).filter fun k =>
    let g := l.source.globals[k]!
    g.own && (g.visibility == 0 || g.visibility == 3)

/-- What notes outside memory refer to, such as glibc's `.note.stapsdt` for its probes. GNU ld keeps that, unless the note is in a group or
describes another section. -/
def Linkage.noted (l : Linkage) : List Key :=
  l.source.files.toList.zipIdx.flatMap fun (file,f) => file.sections.toList.zipIdx.flatMap fun (d,n) =>
    if d.kind == 7 && !d.alloc && d.flags &&& 0x280 == 0 && !l.source.dropped[f]!.contains n then d.relocs.toList.map (l.key f ·.symbol) else []

/-- The names whose definitions stay, whatever refers to them: those of the
command and the script, what other modules can see, and for GNU ld what notes name. -/
def Fate.kept (x : Fate) (index : HashMap String Nat) : List Key :=
  let read := (x.options.script.map fun s => s.expressions.flatMap Scripted.references).getD []
  (roots x.options ++ [x.options.init,x.options.fini] ++ read).filterMap (index[·]?) ++ exported x.options x.link ++
    (if x.options.keepExported then x.link.visible else []) ++ if x.options.lazy then [] else x.link.noted

/-- A note outside memory refers to names, too, and GNU ld reports the missing ones. -/
def Resolved.answered (r : Resolved) (o : Options) : Result Unit := do
  for (file,f) in r.files.toList.zipIdx do
    for (d,n) in file.sections.toList.zipIdx do
      if d.kind == 7 && !d.alloc && !r.dropped[f]!.contains n then
        for q in d.relocs do
          if let some k := r.names[f]![q.symbol]! then
            let g := r.globals[k]!
            require (g.owner != .undefined || !g.strong || o.kind == .shared && !o.defs && g.visibility == 0)
              s!"{file.path}: undefined reference to `{g.name}'"

/-- The groups of an object with the members that it lists for them, without the sections that follow. -/
def ObjectFile.listed (file : ObjectFile) : List Comdat :=
  file.comdats.map fun g => {g with members := g.members.filter fun n => file.groups.any fun ms => ms.contains n && ms.isPrefixOf g.members}

/-- The sections of each file that left with a lost COMDAT copy. A script that throws sections away adds more to `dropped`, and so do sections that describe others. -/
def Resolved.outvoted (r : Resolved) : Array (HashSet Nat) :=
  (r.files.foldl (init := (({} : HashSet String),(#[] : Array (HashSet Nat)))) fun (seen,lost) file =>
    let (seen,members) := Choosing.compete seen file.listed
    (seen,lost.push members)).2

/-- Strong definitions in sections that left only because they describe one of a lost COMDAT copy (SHF_LINK_ORDER), by file and symbol. -/
def Resolved.trailing (r : Resolved) : List (Nat × Nat) :=
  let found := (List.range r.files.size).flatMap fun f =>
    if r.dropped[f]!.isEmpty then [] else
      let file := r.files[f]!
      ((List.range file.symbols.size).filter fun i =>
        let s := file.symbols[i]!
        s.binding != 0 && s.binding != 2 && match s.location with
          | .inside n => r.dropped[f]!.contains n && file.sections[n]!.flags &&& 0x80 != 0
          | _ => false).map (f,·)
  if found.isEmpty then [] else
    let lost := r.outvoted
    found.filter fun (f,i) => match r.files[f]!.symbols[i]!.location with
      | .inside n => !lost[f]!.contains n
      | _ => false

/-- No code can use such a definition, but GNU ld, LLD and Bald still refuse a second strong one of its name. `defined` are the names that the
command itself defines (--defsym). -/
def Resolved.unrivalled (r : Resolved) (defined : List String) : Result Unit := do
  let names := r.trailing.flatMap fun (f,i) => (definedNames r.files[f]!.symbols[i]!.name).map (f,·)
  for (f,name) in names do
    let other := !defined.contains name && r.index[name]?.any fun k => (r.globals[k]!.owner matches .regular ..) && !r.globals[k]!.weak
    require (!other && (names.filter (·.2 == name)).length == 1) s!"{r.files[f]!.path}: multiple definition of `{name}'"

/-- Checks of the chosen files that need no layout. -/
def closed (o : Options) (inputs : List Input) (r : Resolved) : Result Unit := do
  if !o.multiple then r.unrivalled (o.definitions.map (·.name))
  if !o.loose.getD (o.kind == .shared) then r.complete o.lazy (!o.lazy && !o.gc) inputs o.ignored
  if !o.lazy then
    r.consistent
    r.answered o
  if o.alone then
    if let some lib := r.libraries[0]? then throw s!"{lib.path}: shared library in a static link"

/-- GNU ld gives a program at a fixed address no loader if it needs no library. -/
def Options.loader (o : Options) (r : Resolved) : Option String :=
  if !o.lazy && o.kind == .exec && r.libraries.isEmpty then none else o.interp

/-- For each name, the place of the first library that --as-needed left out and that supplies it. -/
def Resolved.passed (libraries : List SharedFile) : HashMap String Nat :=
  libraries.foldl (init := {}) fun places l => if !l.optional then places else
    l.symbols.foldl (init := places) fun places s =>
      let add := fun (places : HashMap String Nat) (name : String) => places.insert name (min l.place (places.getD name l.place))
      if !s.defined then places else
        let places := if s.hidden then places else add places s.name
        match s.version with
        | some v => add places (s.name ++ "@" ++ v)
        | none => places

/-- LLD binds a name once, to the first library that supplies it. A weak reference finds nothing if --as-needed leaves that library
out, even if a later library has the name. -/
def Resolved.forgo (places : HashMap String Nat) (libraries : Array SharedFile) (g : Global) : Global :=
  match g.owner with
  | .shared n _ => if g.regular && !g.strong && (places[g.name]?).any (· < libraries[n]!.place) then {g with owner := .undefined} else g
  | _ => g

/-- Note the libraries that count although they are left out, and for LLD the names that are lost with them. -/
def Resolved.beside (r : Resolved) (lld : Bool) (inputs : List Input) : Resolved :=
  let outside := r.around lld inputs
  {r with outside, globals := if lld then r.globals.map (Resolved.forgo (Resolved.passed outside) r.libraries) else r.globals}

/-- The files, names and options that the rest of the link works with. -/
def settleNames (o : Options) (inputs : List Input) : Result (Fate × HashMap String Nat) := do
  let (r,script) ← resolve o (supplied o inputs)
  let o := {o with script, interp := o.loader r}
  let r ← r.adjust o
  let _ ← closed o inputs r
  let r ← (r.beside o.lazy inputs).localize o
  return (Fate.make o (Thunk.add o (Linkage.make r)),r.index)

/-- The sections of the output, ready to be placed. -/
def gather (fate : Fate) (index : HashMap String Nat) : Result (List Atom) := do
  let atoms ← Live.select fate.link fate.options.gc true (fate.kept index) fate.keeps
  (← atoms.toList.mapM fate.adapt).mapM (edit fate.options fate.link)

/-- The library that a relocation needs: some object cannot do without the name. -/
def Linkage.wants (l : Linkage) (file symbol : Nat) : Option Nat :=
  l.source.globals[l.key file symbol]?.bind fun g =>
    match g.owner with
    | .shared n _ => if g.strong then some n else none
    | _ => none

/-- The libraries that these sections need. -/
def Linkage.demands (l : Linkage) (atoms : List Atom) : List Nat :=
  atoms.flatMap fun a => a.data.relocs.toList.flatMap fun r => (r.symbol :: r.less.toList).filterMap (l.wants a.file)

/-- Keep only some libraries. Nothing defines the names of the others, but they still count for exports. Names of the layout can
go, too. -/
def Resolved.release (r : Resolved) (stays : Nat → Bool) (gone : String → Bool) : Resolved :=
  {r with
    libraries := (((List.range r.libraries.size).filter stays).map (r.libraries[·]!)).toArray
    outside := r.outside ++ ((List.range r.libraries.size).filter (!stays ·)).map (r.libraries[·]!)
    globals := r.globals.map fun g => match g.owner with
      | .shared n s => {g with owner := if stays n then .shared ((List.range n).filter stays).length s else .undefined}
      | .layout moves => {g with owner := if gone g.name then .undefined else .layout moves}
      | _ => g}

/-- The limits of sections that all went away. LLD doesn't define them. A relocation can still use them if the sections describe others
(SHF_LINK_ORDER), since their limits do not keep them. The link then fails, or the name is optional. -/
def Fate.vacant (x : Fate) (atoms : List Atom) : List String :=
  if x.table.isSome then [] else
    let limits := x.link.source.globals.toList.filterMap fun g => (Live.Graph.bounds g.name).bind fun s => match g.owner with
      | .layout _ => some (g.name,s)
      | _ => none
    if limits.isEmpty then [] else
      let kept := HashSet.ofList (atoms.map (·.data.name))
      (limits.filter fun (_,s) => !kept.contains s).map (·.1)

/-- With section collection, LLD keeps an --as-needed library only if a section that stays needs it, and defines the limits only
of a section that stays. -/
def Fate.release (x : Fate) (inputs : List Input) (atoms : List Atom) : Option Fate :=
  if !(x.options.gc && x.options.lazy) then none else
    let used := HashSet.ofList (x.link.demands atoms)
    let given := inputs.flatMap Lazy.flatten
    let stays := fun n => used.contains n || Lazy.firm given x.link.source.libraries[n]!
    let gone := HashSet.ofList (x.vacant atoms)
    if gone.isEmpty && (List.range x.link.source.libraries.size).all stays then none else
      some {x with link := {x.link with source := x.link.source.release stays gone.contains}}

/-- The first library with a definition for this plain name, if the link took it before each object with tentative storage of the name. -/
def Resolved.ahead (r : Resolved) (name : String) : Option (Nat × Nat) := go r.order.toList
where go : List Loaded → Option (Nat × Nat)
  | [] => none
  | .shared l::rest => match r.libraries[l]!.symbols.findIdx? fun s => s.defined && !s.hidden && s.name == name with
    | some i => some (l,i)
    | none => go rest
  | .object f::rest =>
    if r.files[f]!.symbols.any fun s => s.location == .common && s.binding != 0 && (definedNames s.name).contains name then none else go rest
  | .script::rest => go rest

/-- Whether a relocation makes GNU ld copy a library's variable, as it holds the address or the distance and isn't in writable data. It ignores an
address relative to the GOT, on RISC-V a distance that is no instruction, and on AArch64 an address of less than 8 bytes. A distance in writable data
counts on AArch64 at a fixed address. GNU ld refuses a short address there on x86-64, where only a copy makes it possible. -/
def Machine.copies (m : Machine) (pic : Bool) (code : Nat) (rule : Rule) (writes : Bool) : Bool :=
  !(m == .riscv && (code == 57 || code ≥ 0x20000000)) && match rule.value with
  | .relative => !writes || m == .aarch64 && !pic
  | .pageRelative _ | .pageOffset | .pageRest _ => true
  | .address => (!writes || m == .x86 && !rule.pointer m.word) && !(m == .aarch64 && [258,259].contains code)
  | _ => false

/-- The names that some of these sections need a copy of. The instructions count as the input has them. -/
def Linkage.fixed (l : Linkage) (m : Machine) (pic : Bool) (atoms : List Atom) : List Key :=
  atoms.flatMap fun a =>
    let c := l.source.files[a.file]!.sections[a.data.index]!
    c.relocs.toList.filterMap fun r => match m.rule r.code with
      | some rule => if m.copies pic r.code rule c.writes then some (l.key a.file r.symbol) else none
      | none => none

/-- Tentative storage that GNU ld gives up after all for a weak variable of a library: the library came first, its variable has no version, and
a section that stays needs a copy of it, which starts with the library's value. The names, each with the definition in the library. -/
def Fate.lent (x : Fate) (atoms : List Atom) : List (Key × Nat × Nat) :=
  let r := x.link.source
  if x.options.lazy || x.options.kind == .shared || r.storage.isNone || r.libraries.isEmpty then [] else
    let commons := (List.range r.globals.size).filter fun k => match r.globals[k]!.owner with
      | .regular f _ => r.storage == some f && r.globals[k]!.visibility == 0
      | _ => false
    let found := commons.filterMap fun k => (r.ahead r.globals[k]!.name).bind fun (l,i) =>
      let s := r.libraries[l]!.symbols[i]!
      if s.binding == 2 && s.version.isNone && s.kind ≤ 1 then some (k,l,i) else none
    if found.isEmpty then [] else
      let fixed := HashSet.ofList (x.link.fixed x.options.machine x.options.kind.pic atoms)
      found.filter (fixed.contains ·.1)

/-- Let libraries define these names. The storage that the names had goes away, but the copies keep its size. -/
def Resolved.lend (r : Resolved) (names : List (Key × Nat × Nat)) : Resolved :=
  names.foldl (init := r) fun r (k,l,i) => match r.globals[k]!.owner with
    | .regular f s =>
      match r.files[f]!.symbols[s]!.location with
      | .inside n =>
        let c := r.files[f]!.sections[n]!
        {r with globals := r.globals.modify k fun g => {g with owner := .shared l i}, dropped := r.dropped.modify f (·.insert n), lent := r.lent ++ [⟨l,i,c.size,c.align⟩]}
      | _ => r
    | _ => r

/-- GNU ld decides about the storage only once it knows the sections that stay. Storage refers to nothing, so the other sections stay the same. -/
def Fate.lend (x : Fate) (atoms : List Atom) : Option Fate :=
  match x.lent atoms with
  | [] => none
  | names => some {x with link := {x.link with source := x.link.source.lend names}}

/-- The sections of the output, and the link without the libraries that only dead sections need and the storage that a library replaces. -/
def trim (inputs : List Input) (fate : Fate) (index : HashMap String Nat) : Result (Fate × List Atom) := do
  let atoms ← gather fate index
  match (fate.release inputs atoms).or (fate.lend atoms) with
  | none => return (fate,atoms)
  | some fate => return (fate,← gather fate index)

/-- A library needs this name, and only a kept section of the program defines it, where the library cannot see it. -/
def Resolved.secret (r : Resolved) (atoms : List Atom) : Option Global :=
  let kept := HashSet.ofList (atoms.map fun a => (a.file,a.data.index))
  r.globals.toList.find? fun g => g.wanted && g.own && [1,2].contains g.visibility &&
    !(r.libraries.any fun l => l.symbols.any fun s => s.defined && s.name == g.name) &&
    match g.owner with
    | .regular f i => match r.files[f]!.symbols[i]!.location with
      | .inside n => kept.contains (f,n)
      | _ => true
    | _ => true

/-- A library needs the limits of a section that went away. -/
def Resolved.deserted (r : Resolved) (ignored : List String) : Option Global :=
  r.globals.toList.find? fun g => g.wanted && g.owner == .undefined && (Live.Graph.bounds g.name).isSome && !ignored.contains g.name &&
    !(r.libraries.toList ++ r.outside).any fun l => l.symbols.any fun s => s.defined && s.name == g.name

/-- Code that stays uses the limit of a section that went away, and the loader can still give the name a value. LLD then asks for it without the
visibility that its own limits have. We do not. If only a library or removed code uses the name, LLD writes nothing for it. -/
def Fate.forsaken (x : Fate) (atoms : List Atom) : Option Global :=
  if x.options.kind != .shared && x.link.source.libraries.isEmpty then none else
    let gone := x.link.source.globals.toList.filter fun g => g.owner == .undefined && g.visibility == 3 && (Live.Graph.bounds g.name).isSome
    if gone.isEmpty then none else
      let used := HashSet.ofList <| atoms.flatMap fun a => a.data.relocs.toList.flatMap fun r => (r.symbol :: r.less.toList).map fun s =>
        x.link.name (x.link.key a.file s)
      gone.find? (used.contains ·.name)

/-- GNU ld gives some names a value that no program can use, and we do not link a file with a section that uses one: the limits of a section
that is not loaded or that went away, and a definition in a section that never enters the output (SHF_EXCLUDE). -/
def Fate.stray (x : Fate) (atoms : List Atom) : Option String :=
  let files := x.link.source.files.toList
  let used := atoms.flatMap fun a => a.data.relocs.toList.flatMap fun r => (r.symbol :: r.less.toList).map (x.link.key a.file)
  if x.table.isSome then none else (used.eraseDups.filterMap (x.link.source.globals[·]?)).findSome? fun g =>
    let ends := (Live.Graph.bounds g.name).any fun s => match g.owner with
      | .layout _ => !atoms.any (·.data.name == s)
      | .undefined => files.any fun f => f.sections.any fun d => d.name == s && !d.alloc && d.flags &&& 0x80000000 == 0
      | _ => false
    let excluded := g.owner == .undefined && files.any fun f => f.symbols.any fun s => s.binding != 0 && (definedNames s.name).contains g.name &&
      match s.location with
      | .inside n => f.sections[n]!.flags &&& 0x80000000 != 0
      | _ => false
    if ends || excluded then some g.name else none

/-- Code that stays uses a name whose only definition left. If that was in a section that describes one of a lost COMDAT copy, GNU ld, LLD and Bald
refuse even a weak use, and do not put a name of the layout in its place, apart from three in a program for GNU ld. A strong definition in the lost copy itself
turns into an undefined name, which a program needs. They let a shared library leave it to others, which we refuse. A weak one turns into a weak name
that nobody defines. -/
def Fate.deprived (x : Fate) (atoms : List Atom) : Option String :=
  let r := x.link.source
  if x.table.isSome || r.dropped.all (·.isEmpty) then none else
    let used := HashSet.ofList <| atoms.flatMap fun a => a.data.relocs.toList.flatMap fun r => (r.symbol :: r.less.toList).map (x.link.key a.file)
    let bare := (used.toList.filterMap (r.globals[·]?)).filter fun g => match g.owner with
      | .undefined => true
      | .layout _ => !(x.options.definitions.any (·.name == g.name)) && (x.options.lazy || x.options.kind == .shared || !["_end","_edata","__bss_start"].contains g.name)
      | _ => false
    if bare.isEmpty then none else
      let gone := fun (wanted : Bool → Nat → Bool) => HashSet.ofList <| (r.files.toList.zip (r.dropped.toList.zip r.outvoted.toList)).flatMap fun (file,dropped,lost) =>
        if dropped.isEmpty then [] else file.symbols.toList.flatMap fun s => match s.location with
          | .inside n => if s.binding != 0 && dropped.contains n && wanted (lost.contains n) s.binding then definedNames s.name else []
          | _ => []
      let trailing := gone fun lost _ => !lost
      let outvoted := gone fun lost binding => lost && binding != 2
      (bare.find? fun g => trailing.contains g.name || g.owner == .undefined && outvoted.contains g.name).map (·.name)

/-- What GNU ld refuses once files and sections are chosen. The loader only runs the .preinit_array of the program, and
the libraries of a program have to find all names that they need. LLD allows both. -/
def early (fate : Fate) (atoms : List Atom) : Result Unit := do
  let _ ← ({options := fate.options, link := fate.link, atoms := atoms.toArray} : Plan).traces
  if let some name := fate.deprived atoms then throw s!"{name} is defined in a section that was dropped"
  if !fate.options.lazy then
    if let some name := fate.stray atoms then throw s!"{name} belongs to a section that is not in the output"
  if fate.options.lazy then
    if let some g := fate.forsaken atoms then throw s!"{g.name}: limit of a section that nothing uses"
  if fate.options.lazy && !fate.options.loose.getD (fate.options.kind == .shared) then
    if let some g := fate.link.source.deserted fate.options.ignored then throw s!"undefined reference to `{g.name}' in a library"
  if fate.options.kind != .shared && !fate.options.lazy then
    if let some g := fate.link.source.secret atoms then throw s!"hidden symbol {g.name} is referenced by a library"
  if fate.options.kind == .shared && !fate.options.lazy then
    if let some a := atoms.find? (·.data.kind == 16) then
      throw s!"{fate.link.source.files[a.file]!.path}: {a.data.name} is not allowed in a shared library"

def prepare (o : Options) (inputs : List Input) : Result Image := do
  let (fate,index) ← settleNames o inputs
  let (fate,atoms) ← trim inputs fate index
  let _ ← early fate atoms
  let p ← Plan.scan fate.options fate.link atoms.toArray
  let x ← Image.build p
  if o.orphans == .refuse then
    if let some m := x.orphans[0]? then throw m
  return x

/-- Only bytes that pass the audit leave the linker. -/
def Image.emit (x : Image) : Result ByteArray := do
  let b ← x.write
  let _ ← x.audit b
  return b

end SystemLink
