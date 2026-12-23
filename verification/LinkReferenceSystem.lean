import LinkReferenceReader
import SystemLinkFinish
import LinkStaticLower
import CoreLinkArchive
import LinkReferenceSystemScript

/-! Links with a dynamic loader, and static PIEs. Read a job's settings
and inputs for the SystemLink stages, which know no file names, options
or output profiles. -/
namespace LinkReference.System
open CoreLink (Disk)
open Command (Job)
open SystemLink (Input Options)

/-- Options that only fixed-address links or the older dynamic command
understand. -/
private def unsupported := ["--extend-branches",
  "--optimize-layout","--relax-gp","--no-relax-gp","--relax-fast","--no-fortran-common","--archive-mode",
  "--default-version","--host","--glibc","--rust-std","--runtime-library"]

/-- Read the version script and the patterns of names to export. -/
private def scripts [Disk m] (l : Command.Loading) :
    m (SystemLink.VersionScript × List Dynamic.VersionPattern) := do
  let read := fun path => do
    match Dynamic.VersionScript.parse (← Disk.text path) with
    | .ok s => pure s
    | .error e => Disk.fail s!"{path}: {e}"
  let versions ← match l.versionScript with
    | some path => read path
    | none => pure {}
  let mut patterns ← Disk.lift (l.exports.mapM fun p => Dynamic.VersionPattern.parse false false (SystemLink.letters (SystemLink.named p)))
  for (path,_) in l.lists do
    let s ← read path
    if !s.nodes.isEmpty then Disk.fail s!"{path}: a dynamic list has no versions"
    patterns := patterns ++ s.rules.map (·.pattern)
  return (versions,patterns)

/-- `text` holds the placement scripts. -/
def settings [Disk m] (j : Job) (text : Option String) : m Options := do
  Disk.lift (j.refuse unsupported)
  let movable := j.kind != .executable && j.kind != .dynamic
  let script ← match text with
    | none => pure none
    | some t => some <$> Disk.lift (readScript t movable)
  if j.machine.any (· != 62) then Disk.fail s!"{j.kind.describe} requires x86-64"
  let l := j.loading
  if text.isNone && j.options.orphanPolicy.any (· != .place) then
    Disk.fail s!"--orphan-handling is not supported for {j.kind.describe}"
  let shared := j.kind == .shared
  if !shared && l.tags.any (·.1 ≥ 0x70000000) then Disk.fail "-f and -F need -shared"
  if l.base.isSome && ![.executable,.dynamic].contains j.kind then
    Disk.fail s!"--image-base is not supported for {j.kind.describe}"
  if l.base.isSome && text.isSome then Disk.fail "--image-base is not supported with a script, which sets the addresses"
  let bit := fun (b : Bool) (n : Nat) => if b then n else 0
  let (versions,patterns) ← scripts l
  let listed := l.listed || l.lists.any (·.2)
  let out := l.output
  let name := fun (s : LinkObjects.SymbolName) => SystemLink.ofLetters s.bytes
  return {
    output := j.output
    lazy := j.options.flavor == some .lld
    kind := match j.kind with
      | .executable | .dynamic => .exec
      | .pie | .staticPie => .pie
      | .shared => .shared
    interp := match j.kind with
      | .dynamic | .pie => l.interpreter
      | _ => none
    soname := l.soname.map SystemLink.named
    entry := if j.explicitEntry then some (name j.options.start) else
      (script.bind fun (roots,_) => roots.entries.getLast?).map name
    needsEntry := j.explicitEntry
    init := SystemLink.named l.init, fini := SystemLink.named l.fini
    undefined := (j.options.forced ++ (script.elim [] fun (roots,_) => roots.externals)).map name
    runpaths := l.rpaths.eraseDups.map SystemLink.named
    newTags := out.newDtags
    now := l.now
    relro := out.relro
    relr := out.packRelative || j.packRelative == some true
    gnuHash := out.hashStyle != .sysv
    sysvHash := out.hashStyle != .gnu
    frameHeader := j.frameHeader
    buildId := j.finish.buildId.map (·.size)
    gc := j.gc
    exportDynamic := l.exportDynamic
    symbolic := match l.binding with
      -- A dynamic list binds all other names.
      | .ordinary => if listed then .all else .none
      | .functions => if l.strongOnly then .nonWeakFunctions else .functions
      | .all => if l.strongOnly then .nonWeak else .all
    defs := l.noUndefined
    versions, patterns
    exportData := l.exportData
    versionsDefined := l.strictVersions
    loose := l.openLibraries
    execStack := l.executableStack
    pageSize := l.pageSize
    flags1 := l.flags ||| bit out.loader.origin 0x80 ||| bit out.loader.noDelete 0x8 ||| bit out.loader.noOpen 0x40
    origin := out.loader.origin
    tags := l.tags.map fun (n,s) => (n,SystemLink.named s)
    stack := l.stack, forced := l.properties, base := l.base
    copies := l.copies, multiple := l.multiple, unique := l.unique
    definitions := l.definitions.map fun d => ⟨SystemLink.named d.name,d.target.map SystemLink.named,d.value⟩
    required := l.required.map SystemLink.named
    tolerant := l.missing.tolerant, report := l.missing.report, ignored := l.missing.names.map SystemLink.named
    script := script.map (·.2)
    orphans := match j.options.orphanPolicy with
      | none | some .place => .place
      | some .warn => .warn
      | some .error => .refuse
      | some .discard => .discard}

/-- What the readers have to know about the job. -/
private structure Reader where
  finish : LinkFinish.Options
  options : Options

private def Reader.object [Disk m] (r : Reader) (name : String) (hide : Bool) (b : ByteArray) : m SystemLink.ObjectFile :=
  Disk.lift (SystemLink.Finish.edit r.finish r.options name hide b)

private def openArchive [Disk m] (r : Reader) (path : String) (b : ByteArray) (whole : Bool) : m Input := do
  let mut files := #[]
  for x in ← CoreLink.Archive.load path b do
    -- Archives can hold files for other tools, such as Rust metadata.
    if SystemLink.isElf x.data then files := files.push (← r.object x.path (r.finish.excluded path) x.data)
  return .archive files whole

mutual
private def openInput [Disk m] (r : Reader) : ScriptSource.Argument → m Input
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
      if Relr.Elf.number b 16 2 == 3 then
        if mode.static then Disk.fail s!"{path}: shared library in a static part of the link"
        let name := if mode.searched then (System.FilePath.mk path).fileName.getD path else path
        return .shared (← Disk.lift (SystemLink.SharedFile.read path (SystemLink.named name) b)) mode.asNeeded
      return .object (← r.object path false b)
    if CoreLink.Archive.recognizes b then return ← openArchive r path b mode.whole
    Disk.fail s!"{path}: unknown file format"
private def openInputs [Disk m] (r : Reader) : List ScriptSource.Argument → m (List Input)
  | [] => return []
  | x::xs => return (← openInput r x)::(← openInputs r xs)
end

/-- Whether a static executable has the startup files or library of a
real system among its inputs, or a script written for one. SystemLink handles
their indirect functions, unwind records and weak thread-local names, and the
whole script language. Other static links keep the stages that know ROM
overlays and every architecture, unless
an option asks for what only SystemLink can do. -/
def suits [Disk m] (j : Job) : m Bool := do
  if j.finish.relocatable || (j.refuse unsupported).toOption.isNone || j.machine.any (· != 62) then return false
  let (src,text) ← j.read
  if src.machine.any (· != 62) || (text.isNone && j.options.orphanPolicy.any (· != .place)) then return false
  if (j.refuse Command.loaderSettings).toOption.isNone || j.loading.definitions.any (·.target.isSome) then return true
  let foreign := text.any (!freestanding ·)
  -- The freestanding stages cannot give a GOT to PHDRS.
  let table := text.any segmented
  for (path,_) in ScriptSource.filesOf src.files do
    let b ← Disk.read path
    let objects ←
      if CoreLink.Archive.isRegular b then Disk.lift do
        return (← CoreLink.Archive.read b).filterMap (·.data)
      else pure [b]
    if objects.any fun b => SystemLink.isElf b && Relr.Elf.number b 18 2 != 62 then return false
    if objects.any fun b => SystemLink.isElf b && (foreign || table && Pic.usesGot b || StaticLower.needed [b] true) then return true
  return false

/-- Stages 1 to 4: everything up to the finished layout. -/
def plan [Disk m] (j : Job) : m (SystemLink.Image × LinkFinish.Stage × Command.Notes) := do
  let (src,text) ← j.read
  let o ← settings j text
  if src.machine.any (· != 62) then Disk.fail s!"{j.kind.describe} requires x86-64"
  let inputs ← openInputs ⟨j.finish,o⟩ src.files
  if inputs.isEmpty then Disk.fail ("no input files\n" ++ Command.usage)
  Disk.lift do
    let (inputs,report) ← match j.finish.icf with
      | some all => SystemLink.Finish.fold j.finish all o inputs
      | none => pure (inputs,"")
    let x ← SystemLink.prepare o inputs
    let missing ← if o.report then (·.overlooked o) <$> SystemLink.select o inputs else pure []
    let warnings := missing.map fun name => s!"undefined reference to `{name}'"
    let warnings := warnings ++ if o.orphans == .warn then x.orphans else []
    return (x,SystemLink.Finish.stage j.finish x,{
      warnings, report, files := src.scripts.toList ++ ScriptSource.pathsOf src.files})

end LinkReference.System
