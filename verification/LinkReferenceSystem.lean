import LinkReferenceReader
import SystemLink
import LinkStaticLower

/-! Links with a dynamic loader, and static PIEs. Read a job's settings
and inputs for the SystemLink stages, which know no file names, options
or output profiles. -/
namespace LinkReference.System
open Command (Job)
open SystemLink (Input Options)

/-- Options that only fixed-address links or the older dynamic command
understand. -/
private def unsupported := ["--script","--defsym","--orphan-handling","--extend-branches",
  "--optimize-layout","--relax-gp","--relax-fast","--fortran-common","--archive-mode","--flavor",
  "--default-version","--host","--glibc","--rust-std","--runtime-library","--repair"]

private def scripts [Disk m] (l : Command.Loading) :
    m (SystemLink.VersionScript × SystemLink.VersionScript) := do
  let read := fun path => do
    match Dynamic.VersionScript.parse (← Disk.text path) with
    | .ok s => pure s
    | .error e => Disk.fail s!"{path}: {e}"
  let versions ← match l.versionScript with
    | some path => read path
    | none => pure {}
  let mut lists : SystemLink.VersionScript := {}
  for path in l.dynamicLists do
    let s ← read path
    if !s.nodes.isEmpty then Disk.fail s!"{path}: a dynamic list has no versions"
    lists := {s with rules := lists.rules ++ s.rules}
  return (versions,lists)

def settings [Disk m] (j : Job) : m Options := do
  Disk.lift (j.refuse unsupported)
  if j.machine.any (· != 62) then Disk.fail s!"{j.kind.describe} requires x86-64"
  let l := j.loading
  let bit := fun (b : Bool) (n : Nat) => if b then n else 0
  let (versions,dynamicList) ← scripts l
  let out := l.output
  let name := fun (s : LinkObjects.SymbolName) => SystemLink.ofLetters s.bytes
  return {
    output := j.output
    kind := match j.kind with
      | .executable | .dynamic => .exec
      | .pie | .staticPie => .pie
      | .shared => .shared
    interp := match j.kind with
      | .dynamic | .pie => l.interpreter
      | _ => none
    soname := l.soname.map SystemLink.named
    entry := if j.explicitEntry then some (name j.options.start) else none
    init := SystemLink.named l.init, fini := SystemLink.named l.fini
    undefined := j.options.forced.map name
    runpaths := l.rpaths.eraseDups.map SystemLink.named
    newTags := out.newDtags
    now := l.now
    relro := out.relro
    relr := out.packRelative || j.packRelative == some true
    gnuHash := out.hashStyle != .sysv
    sysvHash := out.hashStyle != .gnu
    frameHeader := j.frameHeader
    buildId := l.buildId
    gc := j.gc
    exportDynamic := l.exportDynamic
    symbolic := match l.binding with
      | .ordinary => .none
      | .functions => .functions
      | .all => .all
    defs := l.noUndefined
    versions, dynamicList
    versionsDefined := l.strictVersions
    loose := l.openLibraries
    execStack := l.executableStack
    pageSize := l.pageSize
    flags1 := bit out.loader.origin 0x80 + bit out.loader.noDelete 0x8 + bit l.initFirst 0x20 +
      bit out.loader.noOpen 0x40 + bit l.interpose 0x400 + bit l.noDefaultLibraries 0x800
    origin := out.loader.origin}

private def openArchive [Disk m] (path : String) (b : ByteArray) (whole : Bool) : m Input := do
  let dir := ((System.FilePath.mk path).parent.getD ".").toString
  let mut files := #[]
  for x in ← Disk.lift (SystemLink.archive path b) do
    let (name,data) ← match x with
      | .bytes name data => pure (s!"{path}({name})",data)
      | .external file =>
        let full := if file.startsWith "/" then file else s!"{dir}/{file}"
        pure (full,← Disk.read full)
    -- Archives can hold files for other tools, such as Rust metadata.
    if SystemLink.isElf data then files := files.push (← Disk.lift (SystemLink.ObjectFile.read name data))
  return .archive files whole

mutual
private def openInput [Disk m] : ScriptSource.Argument → m Input
  | .group xs => return .group (← openInputs xs)
  | .file path mode => do
    let b ← Disk.read path
    Command.compiled path b
    if SystemLink.isElf b then
      if Relr.Elf.number b 16 2 == 3 then
        if mode.static then Disk.fail s!"{path}: shared library in a static part of the link"
        let name := if mode.searched then (System.FilePath.mk path).fileName.getD path else path
        return .shared (← Disk.lift (SystemLink.SharedFile.read path (SystemLink.named name) b)) mode.asNeeded
      return .object (← Disk.lift (SystemLink.ObjectFile.read path b))
    if isArchive b || Thin.magic b then return ← openArchive path b mode.whole
    Disk.fail s!"{path}: unknown file format"
private def openInputs [Disk m] : List ScriptSource.Argument → m (List Input)
  | [] => return []
  | x::xs => return (← openInput x)::(← openInputs xs)
end

/-- Whether a static executable has the startup files or library of a
real system among its inputs. SystemLink handles their indirect functions,
unwind records and weak thread-local names. Other static links keep the
stages that know placement scripts and every architecture. -/
def suits [Disk m] (j : Job) : m Bool := do
  if (j.refuse unsupported).toOption.isNone || j.machine.any (· != 62) then return false
  let (src,_) ← j.read
  if src.machine.any (· != 62) then return false
  for (path,_) in ScriptSource.filesOf src.files do
    let b ← Disk.read path
    let objects ←
      if isArchive b then Disk.lift do
        return (← SystemLink.archive path b).filterMap fun | .bytes _ data => some data | .external _ => none
      else pure #[b]
    if objects.any fun b => SystemLink.isElf b && StaticLower.needed [b] true then return true
  return false

/-- Stages 1 to 4: everything up to the finished layout. -/
def plan [Disk m] (j : Job) : m SystemLink.Image := do
  let o ← settings j
  let (src,_) ← j.read
  if src.machine.any (· != 62) then Disk.fail s!"{j.kind.describe} requires x86-64"
  let inputs ← openInputs src.files
  if inputs.isEmpty then Disk.fail ("no input files\n" ++ Command.usage)
  Disk.lift (SystemLink.prepare o inputs)

end LinkReference.System
