import LinkReferenceReader
import LinkReferenceDynamicArchives
import LinkReferenceDynamicGcOrdinary
import LinkDeltaDynamicIO

/-! Links that leave work to a dynamic loader: shared objects and
dynamic PIEs on x86-64. -/
namespace LinkReference.DynamicLink
open Command (Loading openInput)
open LinkReference.Dynamic

/-- A library without a SONAME is recorded by its path as written, or
by its file name after a -l search. -/
private def readInput [Disk m] (path : String) (flags : ScriptSource.Flags) : m Archives.Argument := do
  match ← openInput path flags.whole with
  | .object b | .shared b =>
    let name := if flags.searched then (System.FilePath.mk path).fileName.getD path else path
    return .file flags.asNeeded ⟨b,some (ascii name)⟩
  | .archive a => return if flags.whole then .whole a else .archive a

mutual
private def readArgument [Disk m] : ScriptSource.Argument → m Archives.Argument
  | .file path flags => readInput path flags
  | .group xs => return .group (← readArguments xs)
private def readArguments [Disk m] : List ScriptSource.Argument → m (List Archives.Argument)
  | [] => return []
  | x::xs => return (← readArgument x)::(← readArguments xs)
end

private def snapshot [Disk m] (path : String) : m InputFile := do
  return ⟨← Disk.read path,some (ascii path)⟩

/-- Everything that decides a dynamic image, before any profile or
layout has been chosen. -/
structure Input where
  name : Name
  version : Option Name
  interp : Option Name
  script : VersionScript
  order : Selection.Order
  output : OutputOptions
  runpath : Option Name
  rust : Option ByteArray
  arguments : List Archives.Argument
  runtime : List InputFile
  loading : Loading
  gc : Bool

/-- Options for the static producer. Placement scripts and the target
specific editing passes have no counterpart here yet. -/
private def staticOnly := ["--script","--entry","--undefined","--defsym","--orphan-handling",
  "--extend-branches","--optimize-layout","--relax-gp","--relax-fast","--fortran-common",
  "--archive-mode"]

def read [Disk m] (job : Command.Job) : m Input := do
  Disk.lift (job.refuse staticOnly)
  let l := job.loading
  let order : Selection.Order := if job.options.flavor == some .lld then .lld else .gnu
  let paths := match order with
    | .gnu => l.rpaths.eraseDups
    | .lld => l.rpaths
  let runpath := if paths.isEmpty then none else some (ascii (String.intercalate ":" paths))
  let shared := job.kind == .shared
  if l.host.isSome && (!shared || l.noUndefined) then
    Disk.fail "expected --host with an open shared link"
  -- GNU ld emits NOOPEN and NODELETE only for a shared output.
  let output := if !shared && order == .gnu then
      {l.output with loader.noDelete := false, loader.noOpen := false}
    else l.output
  let script ← match l.versionScript with
    | none => pure ({} : VersionScript)
    | some file => do
      unless l.defaultVersion.isNone && shared do
        Disk.fail "a version script requires a shared object without a default version"
      Disk.lift (VersionScript.parse (← Disk.text file) (order matches .lld))
  if l.binding != .ordinary && !shared then
    Disk.fail "expected a shared object for symbolic binding"
  if l.glibc && shared then Disk.fail "--glibc requires -pie"
  if l.glibc && output.packRelative && job.packRelative != some true then
    Disk.fail "use -z pack-relative-relocs with --glibc"
  let output := {output with packRelative := output.packRelative || job.packRelative == some true}
  if l.rustStd.isSome && !(l.glibc || shared) then
    Disk.fail "--rust-std requires --glibc or -shared"
  let name := if shared then l.soname.getD "<output>" else "<main>"
  let output := {output with named := !shared || l.soname.isSome}
  let (sources,_) ← job.read
  if sources.machine.any (· != 62) then
    Disk.fail "dynamic output requires x86-64"
  return {
    name := ascii name, version := l.defaultVersion.map ascii
    interp := if shared then none else l.interpreter.map ascii
    script, order, output, runpath
    rust := ← l.rustStd.mapM Disk.read
    arguments := ← readArguments sources.files
    runtime := ← l.runtime.mapM snapshot
    loading := l, gc := job.gc}

/-- The profile an input currently falls into, with the source labels
that comparisons with another image need. -/
inductive Plan where
  | startup (x : Libc.Image)
  | mixed (x : TlsStartup.Image)
  | extended (j : Job) (main : Option Nat)
  | language (x : TlsStartup.Image)
  | consumer (x : TlsUse.Image) (labels : List RuntimeLabel)
  | provider (j : Job)
  | plugin (j : Job) (host : Option ByteArray)
  | ordinary (j : Job)

def Plan.target : Plan → LinkDelta.Dynamic.Target
  | .startup x => .startup x
  | .mixed x => .tlsStartup x
  | .extended j main => .extended j main
  | .language x => .language x
  | .consumer x _ => .consumer x
  | .provider j => .provider j
  | .plugin j host => .plugin j host
  | .ordinary j => .ordinary j

def Plan.job : Plan → Job
  | .startup x => x.job
  | .mixed x | .language x => x.consumer.job
  | .consumer x _ => x.job
  | .extended j _ | .provider j | .plugin j _ | .ordinary j => j

private def checkVersions (x : Input) (p : Plan) : Except String Unit := do
  if x.loading.strictVersions then
    let defined := p.job.exports.map (·.name) ++ p.job.privateNames
    if let some n := x.script.required.find? (!defined.contains ·) then
      throw s!"version script names {spell n}, which is not defined"
where spell (n : Name) := String.ofList (n.map Char.ofNat)

def Input.plan (x : Input) (host : Option ByteArray) : Except String Plan := do
  let {name,version,interp,script,order,output,runpath,rust,runtime,loading,gc,..} := x
  let libc := loading.glibc
  let now := loading.now
  let binding := loading.binding
  let exportDynamic := loading.exportDynamic
  let inputs ← Archives.expand order libc rust x.arguments
  let gcRuntime ← if gc && !libc && interp.isNone && rust.isNone then
      GcOrdinary.runtime inputs runtime
    else pure (gc && (libc || rust.isSome))
  if gcRuntime && (script.active || version.isSome || host.isSome) then
    throw "expected unversioned runtime roots for section collection"
  let abi := if libc then Libc.start::Libc.functions else []
  let (files,live,ordinary) ← if gcRuntime then do
      let (fs,p) ← GcRuntime.prepare order inputs runtime abi libc (interp.isNone || exportDynamic) rust
      pure (fs,some p,none)
    else if gc then do
      let (fs,j) ← GcOrdinary.prepare order inputs runtime name version interp now runpath script
        binding output (interp.isNone && !loading.noUndefined) exportDynamic
      pure (fs,none,some j)
    else pure (← Selection.prepare order inputs runtime version abi script,none,none)
  let obj::more := files.objects | throw "no object files to link"
  let others := files.direct.map InputFile.bytes
  let extra := files.runtime.map InputFile.bytes
  let tlsLibrary := others.any TlsUse.hasTemplate
  let languageDep := (others ++ extra).any TlsStartup.languageDependency
  if libc then
    let some loader := interp | throw "--glibc requires -pie"
    if languageDep || tlsLibrary || (!gcRuntime && !others.isEmpty && (← TlsStartup.requested files.objects)) then
      let x ← TlsStartup.prepare loader files.objects others now runpath output rust extra live
      Selection.check files x.consumer.direct
      return .mixed x
    -- The compact C startup path only publishes main.
    let x ← if gcRuntime || (exportDynamic && rust.isNone) then do
        Libc.ordinary loader files.objects files.direct files.runtime now runpath output (← rust.mapM RustStd.read) live
      else Libc.prepareMany loader obj more now rust runpath files.direct files.runtime output
    Selection.check files (x.job.needed.filter fun n => !Libc.system x.rust n)
    if !x.job.extended then return .startup x
    if !(x.tls.isEmpty && x.exceptions.isEmpty && x.rust.isNone && x.classes.isEmpty) then
      return .mixed (← TlsStartup.ordinary x)
    return .extended x.job (some x.main)
  let infos ← files.objects.mapM (Relr.Elf.Objects.readInfoAs 8 1)
  if interp.isNone && (gcRuntime || languageDep || rust.isSome || SharedLanguage.requested infos ||
      (← SharedLanguage.fragments files.objects infos)) then
    if host.isSome then throw "expected a self-contained language library"
    let x ← SharedLanguage.prepare name files.objects others extra
      now runpath output rust version script binding live
    Selection.check files x.consumer.direct
    return .language x
  let tls := infos.any Tls.isProvider
  let consumer := tlsLibrary || infos.any TlsUse.isConsumer ||
    (tls && infos.any fun f => f.sections.any fun s =>
      -- The leaf reader validates property notes separately from TLS storage.
      s.kind != 7 && s.flags &&& 2 != 0 && !LinkObjects.isTls s.flags && s.size > 0)
  if host.isSome && (consumer || tls) then throw "expected an ordinary plugin"
  if (script.active || binding != .ordinary) && (consumer || tls) then
    throw "version scripts and symbolic binding require an ordinary shared object"
  if consumer then
    if interp.isSome || version.isSome then
      throw "expected an unversioned shared TLS consumer with direct dependencies"
    let (x,source) ← TlsUse.assemble name (obj::more) others now runpath output extra
    Selection.check files x.direct
    return .consumer x source.labels
  let j ← match ordinary with
    | some j => pure j
    | none =>
      if tls then do
        Relr.Elf.need (interp.isNone && version.isNone && runpath.isNone && others.isEmpty &&
          extra.isEmpty) "expected unversioned leaf TLS module"
        Tls.prepare name (obj::more) now output
      else
        prepareMany name version interp (obj::more) files.direct files.runtime now runpath script
          binding output (interp.isNone && !loading.noUndefined) exportDynamic (files.scope order)
  Selection.check files j.needed
  if tls then return .provider j
  if host.isSome || Host.requested j then return .plugin j host
  if j.extended then return .extended j none
  return .ordinary j

def plan [Disk m] (job : Command.Job) : m Plan := do
  let x ← read job
  let host ← x.loading.host.mapM Disk.read
  Disk.lift do
    let p ← x.plan host
    checkVersions x p
    return p

end LinkReference.DynamicLink
