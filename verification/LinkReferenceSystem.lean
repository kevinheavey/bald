import LinkReferenceReader
import LinkReferenceNeeded
import SystemLinkFinish
import SystemLinkMeaningOwn
import LinkStaticLower
import CoreLinkArchive
import CoreLinkTasks
import LinkReferenceSystemScript
import SystemLinkReport

/-! Links with a dynamic loader, and static PIEs. Read a job's settings
and inputs for the SystemLink stages, which know no file names, options
or output profiles. -/
namespace LinkReference.System
open CoreLink (Disk)
open Command (Job)
open SystemLink (Input Options)

/-- Options that only fixed-address links understand. -/
private def unsupported := ["--extend-branches",
  "--optimize-layout","--relax-gp","--no-relax-gp","--relax-fast","--no-fortran-common","--archive-mode"]

/-- Read the version script and the patterns of names to export. LLD has its own syntax for sets. -/
private def scripts [Disk m] (l : Command.Loading) (lld : Bool) :
    m (SystemLink.VersionScript × List Dynamic.VersionPattern) := do
  let read := fun path => do
    match Dynamic.VersionScript.read (← Disk.text path) lld with
    | .ok s => pure s
    | .error e => Disk.fail s!"{path}: {e}"
  let versions ← match l.versionScript with
    | some path => read path
    | none => pure {}
  let mut patterns ← Disk.lift (l.exports.mapM fun p => Dynamic.VersionPattern.parse lld false (SystemLink.letters (SystemLink.named p)))
  for (path,_) in l.lists do
    let s ← read path
    if !s.nodes.isEmpty then Disk.fail s!"{path}: a dynamic list has no versions"
    patterns := patterns ++ s.rules.map (·.pattern)
  return (versions,patterns)

/-- For --default-symver: the script gives this version to every name that has none and is not local. -/
def defaulted (s : SystemLink.VersionScript) (version : String) : SystemLink.VersionScript :=
  let v := SystemLink.letters version
  let rules := s.rules.map fun r => if r.version.isEmpty && !r.hidden then {r with version := v} else r
  {s with
    active := true
    nodes := ⟨v,[],false⟩ :: s.nodes
    rules := if rules.any (·.star) then rules else rules ++ [⟨v,false,.glob [.star]⟩]}

/-- GNU ld joins the lists of several options, but leaves out one that stands in the earlier ones as a whole. -/
def together (lists : List String) : String :=
  let add := fun (all next : List String) =>
    if (List.range (all.length+1)).any (next.isPrefixOf <| all.drop ·) then all else all ++ next
  match lists.map (·.splitOn ":") with
  | [] => ""
  | x::xs => ":".intercalate (xs.foldl add x)

/-- The audit libraries of all options in one tag. LLD has no such option. -/
def auditors (tags : List (Nat × String)) : List (Nat × String) :=
  let isAudit := fun (n : Nat) => n == 0x6ffffefc || n == 0x6ffffefb
  let joined := fun (n : Nat) => match tags.filter (·.1 == n) with
    | [] => []
    | xs => [(n,together (xs.map (·.2)))]
  tags.filter (!isAudit ·.1) ++ joined 0x6ffffefc ++ joined 0x6ffffefb

/-- `text` holds the placement scripts. -/
def settings [Disk m] (j : Job) (machine : SystemLink.Machine) (text : Option String) : m Options := do
  let movable := j.kind != .executable && j.kind != .dynamic
  let l := j.loading
  let lld := j.options.flavor == some .lld
  -- Without pages, GNU ld gives a file that can move an address, too.
  let base := l.base.getD (if movable && (lld || l.magic == .demand) then 0 else if lld then 0x200000 else 0x400000)
  -- An address for one section moves those behind it, and -n moves them together, which only a script can say. A comparison looks at the sections of
  -- the other file instead.
  let text' := text.or (if l.starts.isEmpty && l.magic == .demand || j.finish.loadedOnly then none else some (standard base l.magic))
  let script ← match text' with
    | none => pure none
    | some t => (fun (roots,s) => some (roots,{s with adds := s.adds || text.isNone})) <$> Disk.lift (readScript t base)
  if l.erratum843419 && machine != .aarch64 then Disk.fail "--fix-cortex-a53-843419 requires AArch64"
  if text.isNone && j.options.orphanPolicy.any (· != .place) then
    Disk.fail s!"--orphan-handling is not supported for {j.kind.describe}"
  if l.order.isSome && text'.isSome then Disk.fail "--sort-section is not supported with a script, or with options that need one"
  let shared := j.kind == .shared
  -- LLD writes such a program, but it has no PT_INTERP, or the loader can't find its headers, so it crashes.
  if l.magic != .demand && !shared && l.interpreter.isSome then
    Disk.fail "-n and -N do not load the program headers, which a dynamic program needs"
  if !shared && l.tags.any (·.1 ≥ 0x70000000) then Disk.fail "-f and -F need -shared"
  -- The startup code of a static PIE takes the address of its first byte for the distance that it moved, so such a program crashes.
  if l.base.any (· != 0) && j.kind == .staticPie then Disk.fail s!"--image-base is not supported for {j.kind.describe}"
  if l.base.isSome && text.isSome then Disk.fail "--image-base is not supported with a script, which sets the addresses"
  let bit := fun (b : Bool) (n : Nat) => if b then n else 0
  let (versions,patterns) ← scripts l (j.options.flavor == some .lld)
  let versions := if j.given.contains "--default-symver" then
      defaulted versions (SystemLink.named (l.soname.getD (((j.output.splitOn "/").getLast?).getD "")))
    else versions
  if j.finish.exports.isSome && j.given.contains "--default-symver" then
    Disk.fail "--version-exports-section is not supported with --default-symver"
  let listed := l.listed || l.lists.any (·.2)
  let out := l.output
  let name := fun (s : LinkObjects.SymbolName) => SystemLink.ofLetters s.bytes
  -- LLD then writes a PIE without an interpreter. GNU ld has a default for each machine.
  if j.kind == .pie && l.interpreter.isNone && j.options.flavor != some .lld && machine != .x86 then
    Disk.fail "a PIE needs --dynamic-linker PATH or --no-dynamic-linker"
  return {
    machine
    output := j.output
    fixed := j.fixed
    lazy := j.options.flavor == some .lld
    kind := match j.kind with
      | .executable | .dynamic => .exec
      | .pie | .staticPie => .pie
      | .shared => .shared
    interp := match j.kind with
      | .dynamic => l.interpreter
      | .pie => l.interpreter.or (if j.options.flavor == some .lld then none else some SystemLink.nominalLoader)
      | _ => none
    soname := l.soname.map SystemLink.named
    -- Only GNU ld's own script names `_start`, to which INSERT adds. Another one without ENTRY starts at `start`, if there is such a name.
    entry := if j.explicitEntry then some (name j.options.start) else
      ((script.bind fun (roots,_) => roots.entries.getLast?).map name).or (if !lld && script.any (!·.2.adds) then some "start" else none)
    needsEntry := j.explicitEntry
    init := SystemLink.named l.init, fini := SystemLink.named l.fini
    undefined := (j.options.forced ++ (script.elim [] fun (roots,_) => roots.externals)).map name
    -- LLD leaves out a path that is empty as a whole.
    runpaths := (if j.options.flavor == some .lld then (if l.rpaths == [""] then [] else l.rpaths)
      else if l.rpaths.isEmpty then [] else [together l.rpaths]).map SystemLink.named
    newTags := out.newDtags
    now := l.now
    relro := out.relro && l.magic == .demand
    magic := l.magic
    -- LLD sorts only the sections that a script lists.
    order := if j.options.flavor == some .lld then none else l.order
    protect := j.given.contains "-z relro"
    relr := out.packRelative || j.packRelative == some true
    gnuHash := out.hashStyle != .sysv
    sysvHash := out.hashStyle != .gnu
    frameHeader := j.frameHeader
    buildId := j.finish.buildId.map (·.size)
    gc := j.gc
    erratum := l.erratum843419
    exportDynamic := l.exportDynamic
    keepExported := l.keepExported
    -- A dynamic list binds all names that it leaves out, with any of the -Bsymbolic options. In GNU ld, the names of
    -- --export-dynamic-symbol are such a list if one of these options is given.
    symbolic := if listed then .all else match l.binding with
      | .ordinary => .none
      | .functions =>
        if j.options.flavor != some .lld && !(l.exports.isEmpty && l.lists.isEmpty) then (if l.strongOnly then .nonWeak else .all)
        else if l.strongOnly then .nonWeakFunctions else .functions
      | .all => if l.strongOnly then .nonWeak else .all
    -- A shared library can leave names to other modules, without making them weak.
    defs := l.noUndefined && !(l.missing.ignore || l.missing.report)
    versions, patterns
    exportData := l.exportData
    marked := j.options.flavor == some .lld && l.binding == .all && !l.strongOnly
    versionsDefined := l.strictVersions
    loose := if l.missing.report then some true else l.openLibraries
    execStack := l.executableStack
    pageSize := if j.given.contains "-z max-page-size" then l.pageSize else machine.pageSize
    flags1 := l.flags ||| bit out.loader.origin 0x80 ||| bit out.loader.noDelete 0x8 ||| bit out.loader.noOpen 0x40
    origin := out.loader.origin
    lone := l.lone
    tags := (auditors l.tags).map fun (n,s) => (n,SystemLink.named s)
    stack := l.stack, forced := l.properties, base := l.base, starts := l.starts
    copies := l.copies, weakNull := l.weakNull, retpoline := l.retpoline, multiple := l.multiple, unique := l.unique
    definitions := l.definitions.map fun d => ⟨SystemLink.named d.name,
      d.target.map fun t => SystemLink.Finish.wrapped j.finish (j.options.flavor == some .lld) (SystemLink.named t),d.value⟩
    required := l.required.map SystemLink.named
    tolerant := !shared && (l.missing.ignore || l.missing.report)
    report := l.missing.report && !l.missing.ignore && !l.missing.quiet && (!shared || l.noUndefined)
    ignored := if shared && !l.noUndefined then [] else l.missing.names.map SystemLink.named
    script := script.map (·.2)
    orphans := match j.options.orphanPolicy with
      | none | some .place => .place
      | some .warn => .warn
      | some .error => .refuse
      | some .discard => .discard}

/-- What the readers have to know about the job. -/
structure Reader where
  finish : LinkFinish.Options
  options : Options

def Reader.object [Disk m] (r : Reader) (name : String) (hide : Bool) (b : ByteArray) : m SystemLink.ObjectFile :=
  Disk.lift (SystemLink.Finish.edit r.finish r.options name hide b)

def openArchive [Disk m] (r : Reader) (path : String) (b : ByteArray) (whole : Bool) : m Input := do
  let members ← CoreLink.Archive.load path b
  -- Archives can hold files for other tools, such as Rust metadata.
  let files ← Disk.lift <| CoreLink.separately (fun x => SystemLink.Finish.edit r.finish r.options x.path (r.finish.excluded path) x.data)
    (members.toList.filter fun x => SystemLink.isElf x.data)
  return .archive files.toArray whole

mutual
def openInput [Disk m] (r : Reader) : ScriptSource.Argument → m Input
  | .group xs => return .group (← openInputs r xs)
  | .lib xs => do
    let files ← (← openInputs r xs).mapM fun
      | .object f => pure f
      | _ => Disk.fail "expected only objects between --start-lib and --end-lib"
    return .archive files.toArray false
  | .file path mode => do
    let b ← Disk.read path
    Command.compiled path b
    if SystemLink.isElf b then
      if (Relr.Elf.Format.of b).number b 16 2 == 3 then
        if mode.static then Disk.fail s!"{path}: shared library in a static part of the link"
        if r.options.fixed then Disk.fail s!"{path}: shared library after -static, which came first"
        let name := if mode.searched then (System.FilePath.mk path).fileName.getD path else path
        let lib ← Disk.lift (SystemLink.SharedFile.read path (SystemLink.named name) b)
        return .shared (SystemLink.Finish.library r.finish r.options.lazy lib) mode.asNeeded
      return .object (← r.object path false b)
    if CoreLink.Archive.recognizes b then return ← openArchive r path b mode.whole
    Disk.fail s!"{path}: unknown file format"
def openInputs [Disk m] (r : Reader) : List ScriptSource.Argument → m (List Input)
  | [] => return []
  | x::xs => return (← openInput r x)::(← openInputs r xs)
end

/-- The older stages know few machines, and those for others than x86-64 lack thread-local storage, indirect
functions and the unwind records of a C library. -/
private def general (b : ByteArray) : Bool :=
  (SystemLink.Machine.ofFile b).any (!SystemLink.Machine.older.contains ·) || Relr.Elf.number b 18 2 != 62 && match SystemLink.ObjectFile.read "" b with
    | .error _ => false
    | .ok f => f.symbols.any (fun s => s.kind == 6 || s.kind == 10 || s.name == "__libc_start_main") ||
      f.sections.any fun c => c.alloc && c.tls

/-- The ELF files in an input. A thin archive only names its members. -/
private def objects [Disk m] (path : String) : m (List ByteArray) := do
  let b ← Disk.read path
  if CoreLink.Archive.isRegular b then Disk.lift do
    return ((← CoreLink.Archive.read b).filterMap (·.data)).filter SystemLink.isElf
  else if CoreLink.Archive.recognizes b then
    return ((← CoreLink.Archive.load path b).toList.map (·.data)).filter SystemLink.isElf
  else return if SystemLink.isElf b then [b] else []

/-- Whether a section outside memory, such as debug information, refers to a name that no file defines. -/
private def unnamed (files : List ByteArray) : Bool :=
  let infos := files.filterMap fun b => (Relr.Elf.Objects.readInfoAs 8 1 b).toOption.map (b,·)
  let names := (infos.flatMap fun (_,f) => f.symbols.toList).filter fun s => s.binding != 0
  let defined := Std.HashSet.ofList ((names.filter (·.sect != 0)).map (·.name))
  (names.any fun s => s.binding == 1 && s.sect == 0 && !defined.contains s.name) && infos.any fun (b,f) =>
    f.sections.any fun r => r.kind == 4 && (f.sections[r.info]?).any (·.flags &&& 2 == 0) && (List.range (r.size/24)).any fun i =>
      (f.symbols[(StaticRelocations.row b (r.start+24*i)).symbol]?).any fun s => s.binding == 1 && s.sect == 0 && !defined.contains s.name

/-- The freestanding stages know default and hidden thread-local names, and look for each definition even if only dead code uses it.
They also keep a definition of a name that GNU ld's default script assigns, and don't look for names that only unloaded sections use. -/
private def odd (lld : Bool) (files : List ByteArray) : Bool :=
  let infos := files.filterMap fun b => (Relr.Elf.Objects.readInfoAs 8 1 b).toOption
  let names := infos.flatMap fun f => f.symbols.toList.filter fun s => s.kind == 6 && s.binding != 0
  let assigned := SystemLink.Resolved.assignedNames.map SystemLink.letters
  let defined := Std.HashSet.ofList ((names.filter (·.sect != 0)).map (·.name))
  (names.any fun s => !LinkObjects.tlsBinding s || s.sect == 0 && !defined.contains s.name) ||
    (!lld && infos.any fun f => f.symbols.any fun s => s.binding != 0 && s.sect != 0 && assigned.contains s.name) ||
    !lld && unnamed files

/-- Whether a file has a table for stack traces, which the freestanding stages don't join, or a note outside memory with
references, which they don't read. -/
private def framed (b : ByteArray) : Bool := match SystemLink.ObjectFile.read "" b with
  | .error _ => false
  | .ok f => f.sections.any fun s => SystemLink.Traces.named s && s.size != 0 || s.kind == 7 && !s.alloc && !s.relocs.isEmpty

/-- The names of the linker that the freestanding stages supply, except beside thread-local data. -/
private def supplied (name : String) : Bool :=
  (LinkReference.Boundaries.names.map fun s => SystemLink.ofLetters s.name.bytes).contains name ||
    ["__rela_iplt_start","__rela_iplt_end","__preinit_array_start","__preinit_array_end","__init_array_start","__init_array_end",
     "__fini_array_start","__fini_array_end"].contains name || name.startsWith "__start_" || name.startsWith "__stop_"

/-- Whether the files want a name of the linker, or one that is reserved for the implementation, which
no file defines and the freestanding stages don't supply. -/
private def wanting (files : List ByteArray) : Bool :=
  let infos := files.filterMap fun b => (Relr.Elf.Objects.readInfoAs 8 1 b).toOption
  let names := (infos.flatMap fun f => f.symbols.toList).filter fun s => s.binding != 0
  let defined := Std.HashSet.ofList ((names.filter (·.sect != 0)).map (·.name))
  let threads := files.any fun b => match SystemLink.ObjectFile.read "" b with
    | .error _ => false
    | .ok f => f.sections.any fun c => c.alloc && c.tls
  names.any fun s =>
    let name := SystemLink.ofLetters s.name
    s.sect == 0 && !defined.contains s.name && name != "_GLOBAL_OFFSET_TABLE_" &&
      if supplied name then threads else name.startsWith "_"

/-- Whether a static executable has the startup files or library of a
real system among its inputs, or a script written for one, or archives with LLD's rules, which only SystemLink knows. SystemLink handles
their indirect functions, unwind records and weak thread-local names, and the
whole script language, and links with a GOT. Other static links keep the stages that know ROM
overlays and every architecture, unless an option asks for what only SystemLink can do. -/
def suits [Disk m] (j : Job) : m Bool := do
  if j.finish.relocatable || (j.refuse unsupported).toOption.isNone then return false
  let (src,text) ← j.read
  if text.isNone && j.options.orphanPolicy.any (· != .place) then return false
  if (j.refuse Command.loaderSettings).toOption.isNone || j.loading.definitions.any (·.target.isSome) then return true
  -- The freestanding stages only place notes that end at a multiple of four bytes.
  if j.finish.buildId.any (·.size % 4 != 0) || j.gc && j.loading.keepExported then return true
  let foreign := text.any (!freestanding ·)
  let mut all := []
  for (path,_) in ScriptSource.filesOf src.files do
    let files ← objects path
    if CoreLink.Archive.recognizes (← Disk.read path) && j.options.flavor == some .lld &&
      files.all fun b => (SystemLink.Machine.ofFile b).isSome then return true
    let (native,others) := files.partition fun b => SystemLink.Machine.ofFile b == some .x86
    if native.any fun b => foreign || Pic.usesGot b || StaticLower.needed [b] true then return true
    if others.any fun b => foreign || general b then return true
    all := all ++ native
  return odd (j.options.flavor == some .lld) all || all.any framed || text.isNone && wanting all

/-- The machine that `-m` or a script names, or else that of the first file. -/
def target [Disk m] (src : ScriptSource.State) : m SystemLink.Machine := do
  if let some n := src.machine then return (SystemLink.Machine.ofCode n).getD .x86
  for (path,_) in ScriptSource.filesOf src.files do
    if let some b := (← objects path).head? then
      if let some m := SystemLink.Machine.ofFile b then return m
  return .x86

/-- Whether the stages for all kinds of output make this executable. They make each one for x86-64 without a script. -/
def takes [Disk m] (j : Job) : m Bool := do
  if !j.finish.relocatable && (j.refuse unsupported).toOption.isSome then
    let (src,text) ← j.read
    if text.isNone && (← target src) == .x86 then return true
  suits j

/-- The libraries of the command after --copy-dt-needed-entries. -/
def copying (j : Job) (src : ScriptSource.State) : List String :=
  if ["--copy-dt-needed-entries","--add-needed"].any j.given.contains then
    (ScriptSource.filesOf src.files).filterMap fun (path,mode) => if mode.copyNeeded then some path else none
  else []

/-- The inputs for the libraries that a program loads through others. If a library of `paths` that the program needs leads to one of them,
it acts as if the command ended with it after --as-needed. -/
def copied (paths : List String) (o : Options) (inputs : List Input) (more : List SystemLink.SharedFile) :
    CoreLink.Result (List Input) := do
  if paths.isEmpty then return more.map .behind
  let all := more.map Input.behind
  let r ← SystemLink.select {o with tolerant := true} ((Input.placeAll 0 inputs).2 ++ all)
  let named := {r with libraries := r.libraries.filter (paths.contains ·.path)}
  let found := (named.indirect all).map (·.soname)
  -- Other libraries may leave names open, as without the option.
  let quiet := o.alone || o.loose.getD (o.kind == .shared)
  return more.filterMap fun lib =>
    if found.contains lib.soname then some (.shared lib true) else if quiet then none else some (.behind lib)

/-- The libraries that a program loads through others. GNU ld looks for them, unless a library can have undefined names.
LLD does not. -/
def behind [Disk m] (j : Job) (src : ScriptSource.State) (o : Options) (inputs : List Input) : m (List SystemLink.SharedFile) := do
  if (o.lazy || o.alone || o.loose.getD (o.kind == .shared)) && (copying j src).isEmpty then return []
  -- A script can add directories after those of the command.
  Needed.libraries {
    machine := o.machine, sysroot := j.sysroot, links := j.loading.nearby, runs := j.loading.rpaths
    dirs := src.dirs.drop j.dirs.length} (SystemLink.Resolved.shareds inputs)

/-- Whether an object asks for an executable stack. -/
private partial def asksForStack : Input → Bool
  | .object f => f.execStack
  | .archive files _ => files.any (·.execStack)
  | .group xs => xs.any asksForStack
  | .shared .. | .behind _ | .asks _ => false

/-- The objects of the command and of its archives, and whether only a reference loads them. -/
private partial def listed : Input → List (String × Bool)
  | .object f => [(f.path,false)]
  | .archive files whole => files.toList.map (·.path,!whole)
  | .group xs => xs.flatMap listed
  | .shared .. | .behind _ | .asks _ => []

/-- The name of the object that the linker itself adds. -/
private def packagePath : String := "<package metadata>"

/-- An object with the note about the package. It has no say in the features that all objects share. -/
def package (m : SystemLink.Machine) (text : ByteArray) : Input :=
  let data := LinkFinish.packageNote m.format text
  .object {
    path := packagePath, machine := m, flags := 0
    sections := #[default,⟨1,".note.package",7,2,4,data.size,0,0,data,#[]⟩], symbols := #[default]
    comdats := [], groups := [], features := 3, markers := [], execStack := false, bytes := .empty, cuts := #[]}

/-- What --error-execstack and --error-rwx-segments forbid. `asks` says that an input needs an executable stack, and
that the command leaves it to them. -/
def strictly (j : Job) (asks : Bool) (x : SystemLink.Image) : CoreLink.Result Unit := do
  CoreLink.require (!(asks && j.reports.strictStack)) "an input requires an executable stack, which --error-execstack forbids"
  CoreLink.require (!(j.reports.strictCode && x.layout.segments.any fun s => s.kind == 1 && s.flags &&& 3 == 3))
    "a LOAD segment is writable and executable, which --error-rwx-segments forbids"

/-- Add the reports about the layout. LLD writes all of them to standard output. -/
def described (j : Job) (x : SystemLink.Image) (n : Command.Notes) : Command.Notes :=
  let lld := x.plan.options.lazy
  let gone := if j.gc && j.reports.collected then
    SystemLink.removed lld x else []
  {n with
    remarks := if lld then [] else gone
    report := n.report ++ (if lld then String.join (gone.map (· ++ "\n")) else "") ++
      if j.reports.memory then SystemLink.memoryUsage x else ""}

/-- With patterns in `extern "C++"`, each name that the link defines needs a C++ spelling here. -/
def spellings (o : Options) (inputs : List Input) : SystemLink.Result Unit := do
  if !(o.versions.cpp || o.patterns.any (·.cpp)) then return
  let r ← SystemLink.select {o with tolerant := true} inputs
  let own := (r.globals.toList.filter (·.own)).map fun g => (g.name,SystemLink.letters (SystemLink.splitVersion g.name).1)
  if let some (name,_) := own.find? fun x => (CppDemangle.spelling x.2).isNone then
    throw s!"cannot write {name} as C++ does, for the patterns of extern \"C++\""
  if o.versionsDefined then
    let names := own.map fun x => Dynamic.VersionPattern.spelled x.2
    for rule in o.versions.rules do
      if let .cppLiteral name := rule.pattern then
        CoreLink.require (rule.hidden || names.contains name) s!"version script names {SystemLink.ofLetters name}, which is not defined"

/-- For --version-exports-section: the version script with the names that the objects of the link list. -/
def exporting (j : Job) (o : Options) (inputs : List Input) : SystemLink.Result Options := do
  spellings o inputs
  let some version := j.finish.exports | return o
  let r ← SystemLink.select {o with tolerant := true} inputs
  return {o with versions := ← SystemLink.Finish.exporting o.versions version (r.files.toList.flatMap SystemLink.Finish.exportPatterns)}

/-- For --undefined-glob: ask for the names that match a pattern, one pattern after the other. Archive members define them, and in LLD's
mode also libraries. LLD does not keep their sections because of that. A name of a library that an object already mentions stays as it is. -/
def pulling (j : Job) (o : Options) (inputs : List Input) : SystemLink.Result Options := do
  let patterns ← (j.loading.globs.filter (!·.isEmpty)).mapM fun p => do
    -- LLD unescapes a plain name too, so it cannot end in half an escape.
    CoreLink.require (!(o.lazy && (p.toList.reverse.takeWhile (· == '\\')).length % 2 == 1)) s!"--undefined-glob={p}: trailing escape"
    (Dynamic.VersionPattern.parse o.lazy false (SystemLink.letters p)).mapError (s!"--undefined-glob={p}: " ++ ·)
  if patterns.isEmpty then return o
  let files := inputs.flatMap SystemLink.Lazy.flatten
  let own := Std.HashSet.ofList <| files.flatMap fun
    | .object f => (f.symbols.toList.filter (·.binding != 0)).map (·.name)
    | _ => []
  let offered := files.flatMap fun
    | .archive members false => members.toList.flatMap fun f =>
      (f.symbols.toList.filter fun s => s.binding != 0 && s.location != .undefined).flatMap fun s => SystemLink.definedNames s.name
    | .shared lib _ => if !o.lazy then [] else ((lib.symbols.toList.filter (·.defined)).map (·.name)).filter (!own.contains ·)
    | _ => []
  let offered := offered.map fun n => (n,SystemLink.letters n)
  let names := patterns.flatMap fun p => (offered.filter (p.test ·.2)).map (·.1)
  let names := (names.foldl (init := (#[],({} : Std.HashSet String))) fun (out,seen) n =>
    if seen.contains n then (out,seen) else (out.push n,seen.insert n)).1.toList
  return if o.lazy then {o with pulled := names} else {o with undefined := o.undefined ++ names}

/-- For --noinhibit-exec: undefined names and several definitions are no errors. -/
def yielding (j : Job) : Job :=
  if j.forced then {j with loading := j.loading.hushed} else j

/-- What --noinhibit-exec has to report: the first name with several definitions. -/
def clash (j : Job) (o : Options) (inputs : List Input) : List String :=
  if !j.forced || j.loading.multiple then [] else
    match SystemLink.select {o with multiple := false} inputs with
    | .ok _ => []
    | .error e => [e]

/-- Put the names between the inputs, each behind as many as its number says. -/
def between (places : List (String × Nat)) (i : Nat) : List Input → List Input
  | [] => (places.filter (i ≤ ·.2)).map (.asks ·.1)
  | x::xs => (places.filter (·.2 == i)).map (.asks ·.1) ++ x::between places (i+1) xs

/-- Put names between the items of a group. -/
def within (places : List (String × Nat)) : Input → Input
  | .group items => .group (between places 0 items)
  | x => x

/-- The number of inputs before a place on the command, and of items before it in the group where it is. An item of the command can be a script that
names several files, so this reads the command up to there. -/
def placed [Disk m] (j : Job) (n : Nat) (inner : Option Nat) : m (Nat × Option Nat) := do
  let before := j.inputs.take n
  let read := fun items => ScriptSource.read j.wanted j.searchDirs j.sysroot (!j.systemDirs) items
  match inner,j.inputs[n]? with
  | some k,some (.input (.group items)) =>
    let (s,_) ← read (before ++ [.input (.group (items.take k))])
    match s.files.getLast? with
    | some (.group own) => return (s.files.length-1,some own.length)
    | _ => return (s.files.length,none)
  | _,_ => return ((← read before).1.files.length,none)

/-- GNU ld asks for `y` of `--defsym x=y` where the option stands, unless the command also asks for it from the start. LLD asks for it after all files. -/
def asking [Disk m] (j : Job) (o : Options) (inputs : List Input) : m (List Input) := do
  if o.lazy || j.loading.asks.isEmpty || inputs.isEmpty then return inputs
  let own := SystemLink.roots {o with definitions := []}
  let places ← j.loading.asks.mapM fun (name,n,inner) => return (SystemLink.Finish.wrapped j.finish false (SystemLink.named name),← placed j n inner)
  let places := places.filter (!own.contains ·.1)
  let inputs := inputs.zipIdx.map fun (x,i) => within (places.filterMap fun (name,n,inner) => if n == i then inner.map (name,·) else none) x
  return between (places.filterMap fun (name,n,inner) => if inner.isNone then some (name,n) else none) 0 inputs

/-- The inputs of the command, and between them the names that it asks for there. -/
def gathered [Disk m] (j : Job) (src : ScriptSource.State) (o : Options) : m (List Input) := do
  if o.lazy && !j.finish.wrap.isEmpty then
    -- LLD chooses the files before `--wrap` changes their names.
    let plain ← openInputs ⟨{j.finish with wrap := []},o⟩ src.files
    let (chosen,used) ← Disk.lift do SystemLink.Lazy.wrapped (SystemLink.request (← pulling j o plain)) (j.finish.wrap.map CoreLink.spell) plain
    let wrap := j.finish.wrap.filter fun n => (used.lookup (CoreLink.spell n)).isSome
    let wrapBinds := used.map fun (n,strong) => (SystemLink.Finish.raw ("__wrap_" ++ n),strong)
    let inputs ← openInputs ⟨{j.finish with wrap, wrapBinds},o⟩ src.files
    return SystemLink.Lazy.marked o.versions (SystemLink.Lazy.picked chosen inputs)
  let inputs ← openInputs ⟨j.finish,o⟩ src.files
  if o.lazy && inputs.any SystemLink.Lazy.libraries then
    -- LLD keeps a member that only a library asked for, even if it leaves out this library in the end. A weak reference of an object also counts more
    -- than a strong one of a library.
    let (chosen,_) ← Disk.lift do SystemLink.Lazy.wrapped (SystemLink.request (← pulling j o inputs)) [] inputs
    return SystemLink.Lazy.marked o.versions (SystemLink.Lazy.picked chosen inputs)
  asking j o inputs

/-- Stage 1: the script files and other inputs of a job, with its settings. The libraries behind others come last,
and then the note about the package. -/
def opened [Disk m] (j : Job) (lex : ScriptSource.LibraryLexer := ScriptSource.libraryWords) : m (ScriptSource.State × Options × List Input) := do
  let (src,text) ← j.read lex
  let o ← settings (yielding j) (← target src) text
  let inputs ← gathered j src o
  if inputs.isEmpty then Disk.fail ("no input files\n" ++ Command.usage)
  let more ← behind j src o inputs
  let more ← Disk.lift (copied (copying j src) o inputs more)
  let all := (Input.placeAll 0 (inputs ++ more)).2 ++ (j.finish.package.map (package o.machine)).toList
  return (src,← Disk.lift (do exporting j (← pulling j o all) all),all)

/-- The options that depend on the inputs. GNU ld makes the stack executable for an object that asks. -/
def informed (j : Job) (o : Options) (inputs : List Input) : SystemLink.Result Options := do
  let decided := o.lazy || j.stacked
  let asks := !decided && inputs.any asksForStack
  let asks ← if asks then (·.files.any (·.execStack)) <$> SystemLink.select o inputs else pure false
  return {o with execStack := o.execStack || asks,
                 inputs := if j.finish.loadedOnly then (inputs.flatMap listed).filter (·.1 != packagePath) else []}

/-- The objects that the command names itself. -/
private partial def direct : Input → List String
  | .object f => [f.path]
  | .group xs => xs.flatMap direct
  | .archive .. | .shared .. | .behind _ | .asks _ => []

/-- Their places among the files of a link. -/
def named (inputs : List Input) (l : SystemLink.Linkage) : List Nat :=
  let own := Std.HashSet.ofList (inputs.flatMap direct)
  (List.range l.source.files.size).filter fun f => own.contains l.source.files[f]!.path

/-- Stages 2 and 3, without a layout: what the command asks for. -/
def program [Disk m] (j : Job) : m SystemLink.Meaning.Selection := do
  let (_,o,inputs) ← opened j
  Disk.lift do
    let (fate,index) ← SystemLink.settleNames (← informed j o inputs) inputs
    let (fate,atoms) ← SystemLink.trim inputs fate index
    return ⟨fate.options,fate.link,atoms.toArray,.ofList (named inputs fate.link),[]⟩

/-- Stages 1 to 4: everything up to the finished layout. -/
def plan [Disk m] (j : Job) (lex : ScriptSource.LibraryLexer := ScriptSource.libraryWords) : m (SystemLink.Image × LinkFinish.Stage × Command.Notes) := do
  -- A comparison writes nothing.
  Disk.lift (j.refuse (if j.finish.loadedOnly then unsupported else Command.foreignSettings ++ unsupported))
  let (src,o,inputs) ← opened j lex
  Disk.lift do
    let (inputs,report) ← match j.finish.icf with
      | some all => SystemLink.Finish.fold j.finish all o inputs
      | none => pure (inputs,"")
    let own ← informed j o inputs
    let x ← SystemLink.prepare own inputs
    let _ ← strictly j (own.execStack && !o.execStack) x
    let missing ← if o.report then (·.overlooked) <$> SystemLink.select o inputs else pure []
    let warnings := clash j o inputs ++ missing.map fun name => s!"undefined reference to `{name}'"
    let warnings := warnings ++ if o.orphans == .warn then x.orphans else []
    return (x,SystemLink.Finish.stage j.finish x,described j x {
      warnings, report, named := named inputs x.plan.link
      files := src.scripts.toList ++ ScriptSource.pathsOf src.files ++ inputs.filterMap fun | .behind l | .shared l _ => some l.path | _ => none})

end LinkReference.System
