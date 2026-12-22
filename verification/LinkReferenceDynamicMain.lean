import LinkReferenceDynamicArchives
import LinkReferenceArchiveIO
import LinkReferenceDynamicGcOrdinary
import LinkDeltaDynamicIO
import LinkReferenceDynamicData
import LinkReferenceDynamicProgram
import LinkReferenceDynamicChainRun
import LinkReferenceDynamicCopy
import LinkReferenceDynamicPublicationPair
import LinkReferenceDynamicResolverIO
import LinkReferenceDynamicComparePointers
import LinkReferenceDynamicCompareUnwind
import LinkReferenceDynamicTls
import LinkReferenceDynamicTlsConsumer
import LinkReferenceDynamicTlsCompare
import LinkReferenceDynamicTlsStartup
import LinkReferenceDynamicRuntimeHandlers
import LinkReferenceDynamicRuntimeLeaf

/-! Only the command front end accesses files. -/
open LinkReference.Dynamic

private def usage := "usage: link-dynamic [--flavor ld.bfd|ld.lld] ([--repair PREVIOUS] -o|--check|--compare-plt|--compare-got|--compare-tls|--compare-startup|--compare-unwind|--compare-data|--compare-pointers|--compare-code|--compare-scope) FILE | --compare-publication FILE [--max-steps N] | --compare-exit FILE STATUS [--max-steps N|--until-exit] | --check-resolvers FILE STEPS [--bind-not] [--bind-site SITE ...] " ++
  "[--gc-sections] [-z defs|-z undefs|--no-undefined] [--host EXE] [--export-dynamic] [-z lazy|-z now] [-z origin] [-z nodelete] [-z nodlopen] [-z relro|-z norelro] [-z pack-relative-relocs|-z nopack-relative-relocs] " ++
  "[--pack-dyn-relocs=relr|none] [--hash-style=sysv|gnu|both] [--enable-new-dtags|--disable-new-dtags] [-rpath DIRS] [-Bsymbolic|-Bsymbolic-functions] [--as-needed] (-shared -soname NAME [--version NAME | --version-script FILE] [--rust-std LIBSTD] | " ++
  "-pie --dynamic-linker PATH [--glibc [--rust-std LIBSTD]]) INPUT [OBJECT | ARCHIVE | LIBRARY | --as-needed | --no-as-needed ...] [--runtime LIBRARY ...] [--against LIBRARY ...]"

private structure Flags where
  now : Bool := false
  binding : LocalBinding := .ordinary
  output : OutputOptions := {}
  paths : List String := []
  dynRelr : Bool := false
  defs : Bool := false
  host : Option String := none
  exportDynamic : Bool := false
  gc : Bool := false

private def chooseHash (f : Flags) (arg : String) : Except String Flags := do
  let style ← match arg with
    | "sysv" => pure HashStyle.sysv
    | "gnu" => pure HashStyle.gnu
    | "both" => pure HashStyle.both
    | _ => throw "expected sysv, gnu or both for --hash-style"
  return {f with output.hashStyle := style}

/-- Binding and protection are independent. Honor the last setting
of each and keep option arguments intact even if they look like flags. -/
private def flags : List String → Flags → Except String (Flags × List String)
  | [], f => pure (f,[])
  | "--gc-sections"::xs, f => flags xs {f with gc := true}
  | "--no-gc-sections"::xs, f => flags xs {f with gc := false}
  | "-z"::"defs"::xs, f | "--no-undefined"::xs, f => flags xs {f with defs := true}
  | "-z"::"undefs"::xs, f => flags xs {f with defs := false}
  | "--host"::path::xs, f => flags xs {f with host := some path}
  | ["--host"], _ => throw usage
  | "-E"::xs, f | "--export-dynamic"::xs, f => flags xs {f with exportDynamic := true}
  | "--no-export-dynamic"::xs, f => flags xs {f with exportDynamic := false}
  | "-z"::"origin"::xs, f => flags xs {f with output.loader.origin := true}
  | "-z"::"nodelete"::xs, f => flags xs {f with output.loader.noDelete := true}
  | "-z"::"nodlopen"::xs, f => flags xs {f with output.loader.noOpen := true}
  | "-z"::"now"::xs, f => flags xs {f with now := true}
  | "-z"::"lazy"::xs, f => flags xs {f with now := false}
  | "-z"::"relro"::xs, f => flags xs {f with output.relro := true}
  | "-z"::"norelro"::xs, f => flags xs {f with output.relro := false}
  | "-z"::"pack-relative-relocs"::xs, f => flags xs {f with output.packRelative := true}
  | "-z"::"nopack-relative-relocs"::xs, f => flags xs {f with output.packRelative := false}
  | "--pack-dyn-relocs=relr"::xs, f | "--pack-dyn-relocs"::"relr"::xs, f =>
    flags xs {f with dynRelr := true}
  | "--pack-dyn-relocs=none"::xs, f | "--pack-dyn-relocs"::"none"::xs, f =>
    flags xs {f with dynRelr := false}
  | "--pack-dyn-relocs"::_, _ => throw usage
  | "-z"::_, _ => throw usage
  | "--enable-new-dtags"::xs, f => flags xs {f with output.newDtags := true}
  | "--disable-new-dtags"::xs, f => flags xs {f with output.newDtags := false}
  | "-rpath"::p::xs, f | "--rpath"::p::xs, f => flags xs {f with paths := p::f.paths}
  | ["-rpath"], _ | ["--rpath"], _ => throw usage
  | "--hash-style"::arg::xs, f => do flags xs (← chooseHash f arg)
  | ["--hash-style"], _ => throw usage
  | "-Bsymbolic"::xs, f => flags xs {f with binding := .all}
  | "-Bsymbolic-functions"::xs, f => flags xs {f with binding := .functions}
  | "-Bno-symbolic"::xs, f => flags xs {f with binding := .ordinary}
  | x::xs, f => do
    if x.startsWith "--pack-dyn-relocs=" then throw usage
    if x.startsWith "--rpath=" then
      return ← flags xs {f with paths := (x.drop "--rpath=".length).toString::f.paths}
    if x.startsWith "--hash-style=" then
      return ← flags xs (← chooseHash f (x.drop "--hash-style=".length).toString)
    if ["-soname","--version","--version-script","--dynamic-linker","--rust-std"].contains x then
      let arg::tail := xs | throw usage
      let (f,rest) ← flags tail f
      return (f,x::arg::rest)
    let (f,rest) ← flags xs f
    return (f,x::rest)

private def publish (path : String) (b : ByteArray) (exe : Bool) : IO Unit := do
  IO.FS.withFile path .writeNew fun f => f.write b
  if exe then
    IO.setAccessRights path {user := {read := true, write := true, execution := true}}

private def compareRuntime (mode path : String) (x : RuntimeCompare.Subject)
    (alternatives : List ByteArray) : IO Unit := do
  let b ← IO.FS.readBinFile path
  match mode with
  | "--compare-startup" =>
    let p ← IO.ofExcept (RuntimeCompare.pair x b)
    unless alternatives.isEmpty do
      discard <| IO.ofExcept (RuntimeCompare.Application.check p alternatives)
  | "--compare-tls" =>
    if x.job.startup.isSome then discard <| IO.ofExcept (RuntimeCompare.compareTls x b alternatives)
    else
      let c ← IO.ofExcept (RuntimeCompare.Shared.compare x b alternatives)
      if c.block.value.size == 0 && x.imports.isEmpty then
        throw (IO.userError "expected shared TLS storage or an access")
  | "--compare-unwind" => discard <| IO.ofExcept (RuntimeCompare.Unwind.compare x b alternatives)
  | _ => throw (IO.userError usage)

private def withStartup (prior : Option String) (mode path : String) (x : TlsStartup.Image)
    (alternatives : List ByteArray) : IO Unit := do
  match mode with
  | "-o" => publish path (← LinkDelta.Dynamic.materialize prior (.tlsStartup x)) true
  | "--compare-startup" | "--compare-tls" | "--compare-unwind" =>
    compareRuntime mode path (.mixed x false) alternatives
  | "--check" =>
    let _ ← IO.ofExcept (TlsStartup.audit x (← IO.FS.readBinFile path))
    return ()
  | _ => throw (IO.userError usage)

private def withExtended (run : Resolver.Execution.Options) (prior : Option String)
    (mode path : String) (j : Job) (main : Option Nat) (against : List InputFile) : IO Unit := do
  match mode with
  | "-o" => publish path (← LinkDelta.Dynamic.materialize prior (.extended j main)) j.startup.isSome
  | "--check" =>
    let _ ← IO.ofExcept (Copies.audit j main (← IO.FS.readBinFile path))
    pure ()
  | "--check-resolvers" =>
    let c ← IO.ofExcept (Copies.audit j main (← IO.FS.readBinFile path))
    Resolver.Execution.observe run c.group
  | "--compare-publication" =>
    discard <| IO.ofExcept (Publication.MixedPair.compare j main (← IO.FS.readBinFile path) against run.fuel)
  | _ => throw (IO.userError "expected -o, --check, --compare-publication or --check-resolvers for COPY or indirect functions")

private def withPlugin (run : Resolver.Execution.Options) (prior host : Option String)
    (mode path : String) (j : Job) : IO Unit := do
  let exe ← host.mapM fun file => IO.FS.readBinFile file
  match mode with
  | "-o" => publish path (← LinkDelta.Dynamic.materialize prior (.plugin j exe)) false
  | "--check" =>
    let _ ← IO.ofExcept (Plugin.audit j (← IO.FS.readBinFile path) exe)
    pure ()
  | "--check-resolvers" =>
    let c ← IO.ofExcept (Host.Indirect.audit j (← IO.FS.readBinFile path) exe)
    Resolver.Execution.observe run c.group
  | _ => throw (IO.userError "expected -o, --check or --check-resolvers for a plugin")

private def compareExit (j : Job) (other : ByteArray) (libs : List InputFile)
    (status : Nat) (limit : Option Nat) : IO Unit := do
  let pair ← IO.ofExcept (Compare.Scope.compare j other libs)
  let mut attempt := 0
  repeat
    let fuel := limit.getD (Compare.Chain.budget attempt)
    match Compare.Chain.certify pair status fuel with
    | .ok _ => break
    | .error e =>
      if limit.isSome || e != Compare.Chain.exhausted then throw (IO.userError e)
      attempt := attempt+1

private def readInput (file : String) : IO InputFile := do
  return ⟨← IO.FS.readBinFile file,some (ascii file)⟩

private def readInputs (initial : Bool) (args : List String) : IO (List Archives.Argument) := do
  let mut asNeeded := initial
  let mut inputs := []
  for arg in args do
    match arg with
    | "--as-needed" => asNeeded := true
    | "--no-as-needed" => asNeeded := false
    | file =>
      let input ← readInput file
      let b := input.bytes
      if LinkReference.isArchive b || LinkReference.Thin.magic b then
        inputs := .archive (← LinkReference.Archive.snapshot file b false) :: inputs
      else
        inputs := .file asNeeded input :: inputs
  return inputs.reverse

def main (args : List String) : IO Unit := do
  let (order,args) ← match args with
    | "--flavor"::"ld.bfd"::tail => pure (Selection.Order.gnu,tail)
    | "--flavor"::"ld.lld"::tail => pure (Selection.Order.lld,tail)
    | "--flavor"::_ => throw (IO.userError usage)
    | _ => pure (Selection.Order.gnu,args)
  let (prior,args) := match args with
    | "--repair"::previous::xs => (some previous,xs)
    | _ => (none,args)
  let mode::path::opts := args | throw (IO.userError usage)
  if prior.isSome && mode != "-o" then throw (IO.userError usage)
  let build := LinkDelta.Dynamic.materialize prior
  let (run,opts) ← if mode == "--check-resolvers" then IO.ofExcept (Resolver.Execution.options opts)
    else if mode == "--compare-publication" then
      match opts with
      | "--max-steps"::n::tail =>
        let some fuel := n.toNat? | throw (IO.userError "expected an instruction limit")
        pure ({fuel},tail)
      | _ => pure ({fuel := 4096},opts)
    else pure (({} : Resolver.Execution.Options),opts)
  let (status,limit,opts) ← if mode == "--compare-exit" then do
      let value::tail := opts | throw (IO.userError usage)
      let some n := value.toNat? | throw (IO.userError usage)
      unless n < 256 do throw (IO.userError "exit status must fit in one byte")
      match tail with
      | "--until-exit"::rest => pure (n,none,rest)
      | "--max-steps"::value::rest =>
        let some fuel := value.toNat? | throw (IO.userError "expected an instruction limit")
        pure (n,some fuel,rest)
      | ["--max-steps"] => throw (IO.userError "missing instruction limit")
      | _ => pure (n,some Compare.Chain.defaultFuel,tail)
    else pure (0,none,opts)
  let (⟨now,binding,output,paths,dynRelr,defs,host,exportDynamic,gc⟩,opts) ← IO.ofExcept (flags opts {})
  let paths := match order with
    | .gnu => paths.reverse.eraseDups
    | .lld => paths.reverse
  let runpath := if paths.isEmpty then none else some (ascii (String.intercalate ":" paths))
  let (asNeeded,opts) := match opts with
    | "--as-needed"::tail => (true,tail)
    | "--no-as-needed"::tail => (false,tail)
    | _ => (false,opts)
  let (name,version,interp,files) ← match opts with
    | "-shared"::"-soname"::name::"--version"::v::tail =>
      pure (name,some (ascii v),none,tail)
    | "-shared"::"-soname"::name::tail => pure (name,none,none,tail)
    | "-pie"::"--dynamic-linker"::loader::tail => pure ("<main>",none,some (ascii loader),tail)
    | _ => throw (IO.userError usage)
  if host.isSome && (interp.isSome || defs || !["-o","--check","--check-resolvers"].contains mode) then
    throw (IO.userError "expected --host with an open shared link")
  -- GNU ld emits NOOPEN and NODELETE only for a shared output.
  let output := if interp.isSome && order == .gnu then
      {output with loader.noDelete := false, loader.noOpen := false}
    else output
  let (script,files) := match files with
    | "--version-script"::file::rest => (some file,rest)
    | opt::rest =>
      if opt.startsWith "--version-script=" then
        (some (opt.drop "--version-script=".length).toString,rest)
      else (none,files)
    | [] => (none,files)
  let script ← match script with
    | none => pure ({} : VersionScript)
    | some file => do
      unless version.isNone && interp.isNone do throw (IO.userError usage)
      let lld := match order with | .gnu => false | .lld => true
      IO.ofExcept (VersionScript.parse (← IO.FS.readFile file) lld)
  if binding != .ordinary && interp.isSome then
    throw (IO.userError "expected a shared object for symbolic binding")
  let (libc,files) := match files with
    | "--glibc"::tail => (true,tail)
    | _ => (false,files)
  -- The last setting of each switch is independent. GNU packing
  -- takes priority and also requests the glibc loader capability.
  if libc && dynRelr && !output.packRelative then
    throw (IO.userError "use -z pack-relative-relocs with --glibc")
  let output := {output with packRelative := output.packRelative || dynRelr}
  let (rust,files) ← match files with
    | "--rust-std"::lib::tail =>
      unless libc || interp.isNone do throw (IO.userError usage)
      pure (some (← IO.FS.readBinFile lib),tail)
    | _ => pure (none,files)
  let optional := mode == "--compare-tls" || mode == "--compare-startup" ||
    ["--compare-pointers","--compare-unwind","--compare-publication"].contains mode
  let independent := optional || ["--compare-exit","--compare-code","--compare-scope"].contains mode
  let (files,against) ← match files.splitOn "--against" with
    | [fs,lib::libs] => do
      unless independent do throw (IO.userError usage)
      pure (fs,← (lib::libs).mapM readInput)
    | [fs] => do
      if independent && !optional then throw (IO.userError usage)
      pure (fs,[])
    | _ => throw (IO.userError usage)
  let (direct,runtime) ← match files.splitOn "--runtime" with
    | [ds] => pure (ds,[])
    | [ds,r::rs] => pure (ds,r::rs)
    | _ => throw (IO.userError usage)
  let inputs ← IO.ofExcept (Archives.expand order libc rust (← readInputs asNeeded direct))
  let alternatives := against.map InputFile.bytes
  let runtime ← runtime.mapM readInput
  let gcRuntime ← if gc && !libc && interp.isNone && rust.isNone then
      IO.ofExcept (GcOrdinary.runtime inputs runtime)
    else pure (gc && (libc || rust.isSome))
  if gcRuntime && (script.active || version.isSome || host.isSome) then
    throw (IO.userError "expected unversioned runtime roots for section collection")
  let abi := if libc then Libc.start::Libc.functions else []
  let (files,live,ordinary) ← if gcRuntime then do
      let (fs,p) ← IO.ofExcept (GcRuntime.prepare order inputs runtime abi libc
        (interp.isNone || exportDynamic) rust)
      pure (fs,some p,none)
    else if gc then do
      let (fs,j) ← IO.ofExcept (GcOrdinary.prepare order inputs runtime (ascii name) version interp
        now runpath script binding output (interp.isNone && !defs) exportDynamic)
      pure (fs,none,some j)
    else do
      pure (← IO.ofExcept (Selection.prepare order inputs runtime version abi script),none,none)
  let obj::more := files.objects | throw (IO.userError usage)
  let others := files.direct.map InputFile.bytes
  let extra := files.runtime.map InputFile.bytes
  let tlsLibrary := others.any TlsUse.hasTemplate
  let languageDep := (others ++ extra).any TlsStartup.languageDependency
  if libc then
    let some loader := interp | throw (IO.userError usage)
    if languageDep || tlsLibrary || (!gcRuntime && !others.isEmpty && (← IO.ofExcept (TlsStartup.requested files.objects))) then
      let x ← IO.ofExcept (TlsStartup.prepare loader files.objects others now runpath output rust extra live)
      IO.ofExcept (Selection.check files x.consumer.direct)
      return ← withStartup prior mode path x alternatives
    -- The compact C startup path only publishes main.
    let x ← IO.ofExcept (if gcRuntime || (exportDynamic && rust.isNone) then do
        Libc.ordinary loader files.objects files.direct files.runtime now runpath output (← rust.mapM RustStd.read) live
      else Libc.prepareMany loader obj more now rust runpath files.direct files.runtime output)
    IO.ofExcept (Selection.check files (x.job.needed.filter fun n => !Libc.system x.rust n))
    if ["--compare-startup","--compare-tls","--compare-unwind"].contains mode && !x.job.extended then
      return ← compareRuntime mode path (.executable x) alternatives
    if x.job.extended then
      if !(x.tls.isEmpty && x.exceptions.isEmpty && x.rust.isNone && x.classes.isEmpty) then
        return ← withStartup prior mode path (← IO.ofExcept (TlsStartup.ordinary x)) alternatives
      return ← withExtended run prior mode path x.job (some x.main) against
    match mode with
    | "-o" => return ← publish path (← build (.startup x)) true
    | "--check" =>
      let _ ← IO.ofExcept (Libc.audit x (← IO.FS.readBinFile path))
      return ()
    | _ => throw (IO.userError usage)
  let infos ← IO.ofExcept (files.objects.mapM (Relr.Elf.Objects.readInfoAs 8 1))
  if interp.isNone && (gcRuntime || languageDep || rust.isSome || SharedLanguage.requested infos ||
      (← IO.ofExcept (SharedLanguage.fragments files.objects infos))) then
    if host.isSome then throw (IO.userError "expected a self-contained language library")
    let x ← IO.ofExcept (SharedLanguage.prepare (ascii name) files.objects others extra
      now runpath output rust version script binding live)
    IO.ofExcept (Selection.check files x.consumer.direct)
    match mode with
    | "--compare-unwind" | "--compare-tls" => return ← compareRuntime mode path (.mixed x true) alternatives
    | "-o" => return ← publish path (← build (.language x)) false
    | "--check" =>
      let _ ← IO.ofExcept (SharedLanguage.audit x (← IO.FS.readBinFile path))
      return ()
    | _ => throw (IO.userError usage)
  let tls := infos.any Tls.isProvider
  let consumer := tlsLibrary || infos.any TlsUse.isConsumer ||
    (tls && infos.any fun f => f.sections.any fun s =>
      -- The leaf reader validates property notes separately from TLS storage.
      s.kind != 7 && s.flags &&& 2 != 0 && !LinkObjects.isTls s.flags && s.size > 0)
  if host.isSome && (consumer || tls) then
    throw (IO.userError "expected an ordinary plugin")
  if (script.active || binding != .ordinary) && (consumer || tls) then
    throw (IO.userError "version scripts and symbolic binding require an ordinary shared object")
  if consumer then
    if interp.isSome || version.isSome then
      throw (IO.userError "expected an unversioned shared TLS consumer with direct dependencies")
    let (x,source) ← IO.ofExcept (TlsUse.assemble (ascii name) (obj::more) others now runpath output extra)
    IO.ofExcept (Selection.check files x.direct)
    match mode with
    | "-o" => return ← publish path (← build (.consumer x)) false
    | "--check" =>
      let _ ← IO.ofExcept (TlsUse.audit x (← IO.FS.readBinFile path))
      return ()
    | "--compare-tls" | "--compare-unwind" =>
      -- Unsized assembly needs the original input section boundaries
      -- supplied to Shared.compare. Both paths check the eager ABI.
      if mode == "--compare-tls" && TlsCompare.dedicated x &&
          !x.job.exports.any (fun e => e.kind == 2 && e.size == 0) then
        discard <| IO.ofExcept (TlsCompare.compare x (← IO.FS.readBinFile path))
        if alternatives.isEmpty then return ()
      let lib : TlsStartup.Image := ⟨x,0,[],[],[],none,source.labels⟩
      return ← compareRuntime mode path (.mixed lib true) alternatives
    | _ => throw (IO.userError usage)
  let j ← IO.ofExcept (if let some j := ordinary then pure j else if tls then do
      Relr.Elf.need (interp.isNone && version.isNone && runpath.isNone && others.isEmpty &&
        extra.isEmpty) "expected unversioned leaf TLS module"
      Tls.prepare (ascii name) (obj::more) now output
    else prepareMany (ascii name) version interp (obj::more) files.direct files.runtime now runpath script binding output
      (allowHost := interp.isNone && !defs) (exportDynamic := exportDynamic)
      (scope := files.scope order))
  IO.ofExcept (Selection.check files j.needed)
  if tls && mode == "--compare-tls" then
    if !alternatives.isEmpty then throw (IO.userError "leaf TLS modules have no dependencies")
    discard <| IO.ofExcept (RuntimeCompare.Leaf.compare j (← IO.FS.readBinFile path))
    return ()
  if host.isSome || Host.requested j then return ← withPlugin run prior host mode path j
  if j.extended || mode == "--check-resolvers" then return ← withExtended run prior mode path j none against
  match mode with
  | "-o" =>
    let b ← build (if tls then .provider j else .ordinary j)
    publish path b interp.isSome
  | "--compare-publication" =>
    let libs := if against.isEmpty then j.libraries.map InputFile.ofSource else against
    let _ ← IO.ofExcept (Publication.Program.check j (← IO.FS.readBinFile path) libs)
    pure ()
  | "--compare-unwind" =>
    let libs := if against.isEmpty then j.libraries.map InputFile.ofSource else against
    let _ ← IO.ofExcept (Compare.Unwind.compare j (← IO.FS.readBinFile path) libs)
    pure ()
  | "--compare-plt" =>
    let _ ← IO.ofExcept (Compare.compareWith j (← IO.FS.readBinFile path) Compare.observe)
    pure ()
  | "--compare-got" =>
    let _ ← IO.ofExcept (Compare.compareWith j (← IO.FS.readBinFile path) Compare.observeGot)
    pure ()
  | "--compare-pointers" =>
    let _ ← IO.ofExcept (Compare.Pointers.compare j (← IO.FS.readBinFile path) against)
    pure ()
  | "--compare-scope" =>
    let _ ← IO.ofExcept (Compare.Scope.compare j (← IO.FS.readBinFile path) against)
    pure ()
  | "--compare-exit" =>
    compareExit j (← IO.FS.readBinFile path) against status limit
  | "--compare-code" =>
    let _ ← IO.ofExcept (Compare.Code.compare j (← IO.FS.readBinFile path) against)
    pure ()
  | "--compare-data" =>
    let _ ← IO.ofExcept (Compare.compareWith j (← IO.FS.readBinFile path) Compare.observeData)
    pure ()
  | "--check" =>
    let image ← IO.FS.readBinFile path
    IO.ofExcept (if tls then (Tls.audit j image).map (fun _ => ())
      else (audit j image).map (fun _ => ()))
  | _ => throw (IO.userError usage)
