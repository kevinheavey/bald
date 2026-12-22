import LinkReferenceArchiveIO
import LinkReferenceRiscVLayout
import LinkReferenceRiscVFast
import LinkReferenceArchArchive
import LinkDeltaFrontendIO
import LinkReferenceArchAudit
import LinkReferenceAArch64Interior
import LinkReferenceBranchRange
import LinkPicRuntime
import LinkPicRepair
import LinkPicScriptAudit
import LinkPicFixedAudit
import LinkReferenceEmptyAudit
import LinkReferenceFrameAudit
import LinkReferenceStripped
import LinkReferenceSequence
import LinkStaticInputs
import LinkStaticImage
import LinkReferenceArchScript
import LinkReferenceScriptDataBounds
import LinkReferenceScriptProvide
import LinkReferenceScriptPhdrRuntimeAudit
import LinkReferenceScriptProperty
import LinkReferenceOverlayAudit
import LinkReferenceScriptRoots
import LinkReferenceScriptOrigins
import LinkReferenceScriptSource

/-! Small Linux front end. Only the IO boundary handles filenames.
The checks read the same input snapshots as the producer. -/
open LinkReference LinkObjects
open LinkReference.ScriptSource (Argument Item)

private def usage :=
  "usage: link-reference ([--repair PREVIOUS] -o|--check|--audit|--audit-stripped) FILE [-e NAME] [-u NAME] " ++
  "[-T SCRIPT] [-L DIR] [-l LIBRARY] [--relax|--relax-fast|--no-relax] [--relax-gp|--no-relax-gp] [--extend-branches] [--optimize-layout] " ++
  "[--runtime|--eh-frame-hdr] [-static-pie] [--gc-sections] [--defsym=NAME=VALUE] " ++
  "[-z pack-relative-relocs|nopack-relative-relocs] " ++
  "[--orphan-handling=place|warn|error|discard] " ++
  "[--whole-archive|--no-whole-archive] " ++
  "[--flavor ld.bfd|ld.lld] [--fortran-common|--no-fortran-common|--archive-mode=gnu] (OBJ | ARCHIVE | --start-group INPUT... --end-group)..."

private def symbol (raw : String) : ResultOf SymbolName := do
  let xs := raw.toUTF8.data.toList.map UInt8.toNat
  if h : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then
    return ⟨xs,h.1,h.2.1,h.2.2⟩
  throw "invalid symbol name"

private def numberArg (s : String) : ResultOf Nat := do
  let hex := s.startsWith "0x" || s.startsWith "0X"
  let digits := if hex then (s.drop 2).toString else s
  if digits.isEmpty || (!hex && digits.length > 1 && digits.startsWith "0") then throw usage
  let base := if hex then 16 else 10
  let mut value := 0
  for c in digits.toList do
    let d := "0123456789abcdef".toList.idxOf c.toLower
    if d ≥ base then throw usage
    value := value * base + d
    if value ≥ 2^64 then throw "assignment outside ELF64"
  return value

private def definition (raw : String) : ResultOf Assignment := do
  let [name,value] := raw.splitOn "=" | throw usage
  return ⟨← symbol name,← numberArg value,none⟩

private structure Arguments where
  options : LinkOptions := {}
  explicitEntry : Bool := false
  gc : Bool := false
  runtime : Bool := false
  relax : Option Bool := none
  extend : Bool := false
  optimizeLayout : Bool := false
  fast : Bool := false
  pie : Bool := false
  pack : Bool := true
  gp : Option Bool := none
  dirs : List String := []
  whole : Bool := false
  items : List Item := []
  /-- The open groups, innermost first. -/
  groups : List (List Argument) := []

private def Arguments.add (a : Arguments) (x : Argument) : Arguments :=
  match a.groups with
  | xs :: rest => { a with groups := (x :: xs) :: rest }
  | [] => { a with items := .input x :: a.items }

private def Arguments.addFile (a : Arguments) (path : String) : Arguments :=
  a.add (.file path a.whole)

private def option (a : Arguments) (flag arg : String) : ResultOf Arguments := do
  match flag with
  | "-e" | "--entry" =>
    return { a with options.start := ← symbol arg, explicitEntry := true }
  | "-u" | "--undefined" =>
    return { a with options.forced := (← symbol arg) :: a.options.forced }
  | "--orphan-handling" =>
    let policy : Relr.Dynamic.Script.OrphanPolicy ← match arg with
      | "place" => pure .place
      | "warn" => pure .warn
      | "error" => pure .error
      | "discard" => pure .discard
      | _ => throw usage
    return {a with options.orphanPolicy := some policy}
  | "-T" | "--script" =>
    if !a.groups.isEmpty || a.items.any (fun | .script s _ => s == arg | _ => false) then throw usage
    return { a with items := .script arg a.whole :: a.items }
  | "-L" | "--library-path" => return {a with dirs := arg :: a.dirs}
  | "-l" | "--library" =>
    return a.addFile ("-l" ++ arg)
  | "--flavor" =>
    match arg with
    | "ld.bfd" => return {a with options.flavor := some .gnu, options.archiveMode := .gnu}
    | "ld.lld" =>
      let mode := if a.options.archiveMode == .gnu then .lazy else a.options.archiveMode
      return {a with options.flavor := some .lld, options.archiveMode := mode}
    | _ => throw usage
  | "-z" =>
    match arg with
    | "pack-relative-relocs" => return { a with pack := true }
    | "nopack-relative-relocs" => return { a with pack := false }
    | _ => throw usage
  | "--defsym" =>
    return { a with options.definitions := (← definition arg) :: a.options.definitions }
  | _ => throw usage

private def parse (a : Arguments) : List String → ResultOf Arguments
  | [] => if a.groups.isEmpty then pure a else throw usage
  | arg :: rest => do
    match arg with
    | "--" =>
      if !a.groups.isEmpty then throw usage
      return { a with items := (rest.reverse.map fun s => .literal s a.whole) ++ a.items }
    | "--end-group" =>
      let xs :: outer := a.groups | throw usage
      let a := { a with groups := outer }
      -- Empty library lists from a build system have no search boundary.
      parse (if xs.isEmpty then a else a.add (.group xs.reverse)) rest
    | "--whole-archive" => parse { a with whole := true } rest
    | "--no-whole-archive" => parse { a with whole := false } rest
    | "--start-group" => parse { a with groups := [] :: a.groups } rest
    | "--fortran-common" => parse { a with options.archiveMode := .fortran } rest
    | "--no-fortran-common" => parse { a with options.archiveMode := .lazy } rest
    | "--archive-mode=gnu" => parse { a with options.archiveMode := .gnu } rest
    | "-static-pie" | "--static-pie" => parse { a with pie := true } rest
    | "--runtime" | "--eh-frame-hdr" => parse { a with runtime := true } rest
    | "--optimize-layout" => parse { a with optimizeLayout := true } rest
    | "--extend-branches" => parse { a with extend := true } rest
    | "--relax-gp" => parse { a with gp := some true } rest
    | "--no-relax-gp" => parse { a with gp := some false } rest
    | "--relax-fast" => parse { a with relax := some true, fast := true } rest
    | "--relax" => parse { a with relax := some true, fast := false } rest
    | "--no-relax" => parse { a with relax := some false, fast := false } rest
    | "--gc-sections" => parse { a with gc := true } rest
    | "--no-gc-sections" => parse { a with gc := false } rest
    | _ =>
      if ["-z","-L","-l","--library-path","--library","-T","-e","--entry","-u","--undefined","--defsym","--script","--orphan-handling","--flavor"].contains arg then
        let value :: tail := rest | throw usage
        parse (← option a arg value) tail
      else if ["-T","-L","-l"].any (arg.startsWith ·) then
        parse (← option a (arg.take 2).toString (arg.drop 2).toString) rest
      else if arg.startsWith "-" then
        let some flag := ["--library-path","--library","--entry","--undefined","--defsym","--script","--orphan-handling","--flavor"].find? (fun f => arg.startsWith (f ++ "="))
          | throw usage
        parse (← option a flag (arg.drop (flag.length + 1)).toString) rest
      else parse (a.addFile arg) rest

private inductive Bundle where
  | required (xs : List Whole.Input)
  | lazyRun (libs : List Archive)
  | group (libs : List Archive)
  | mixed (items : List (Sequence.Tree Sequence.Item))

private def readItem (name : String) (whole : Bool) : IO Sequence.Item := do
  let b ← IO.FS.readBinFile name
  if !isArchive b && !Thin.magic b then return .required (.object b)
  let a ← Archive.snapshot name b whole
  if whole then return .required (.archive a)
  return .library a

mutual
private def readTree : Argument → IO (Sequence.Tree Sequence.Item)
  | .file name whole => return .leaf (← readItem name whole)
  | .group xs => return .group (← readTrees xs)
private def readTrees : List Argument → IO (List (Sequence.Tree Sequence.Item))
  | [] => return []
  | x :: xs => return (← readTree x) :: (← readTrees xs)
end

/-- A joint search settles the first pending request from any library.
GNU mode instead finishes a pass over the group before it starts again. -/
private def readBundle (gnu : Bool) : Argument → IO Bundle
  | .file name whole => do
    match ← readItem name whole with
    | .required x => return .required [x]
    | .library a => return .lazyRun [a]
  | .group xs => do
    let trees ← readTrees xs
    let items := Sequence.Tree.leavesAll trees
    let libs := items.filterMap fun | .library a => some a | _ => none
    if libs.isEmpty then return .required (Sequence.inputs trees)
    if libs.length == items.length && !(gnu && libs.length > 1) then return .group libs
    return .mixed trees

/-- Preserve the default joint search for a run of ordinary archives.
An explicit group always has its own search boundary. GNU mode scans
ungrouped archives one at a time. -/
private def bundle (gnu : Bool) (item : Bundle) (tail : List Bundle) : List Bundle :=
  match item, tail with
  | .required xs, .required ys :: rest => .required (xs ++ ys) :: rest
  | .lazyRun xs, .lazyRun ys :: rest =>
    if gnu then item :: tail else .lazyRun (xs ++ ys) :: rest
  | _, _ => item :: tail

private def stage : Bundle → Sequence.Stage
  | .required xs => .required xs
  | .lazyRun libs | .group libs => .group libs
  | .mixed items => .mixed items

/-- GNU assemblers commonly mark .eh_frame as plain PROGBITS.
Scripted links must reserve the compacted outputs before placement. -/
private def scriptedFrames (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Bool := Id.run do
  let some names := f.sections[Relr.Elf.Objects.sectionNames b]? | return false
  for s in f.sections do
    if s.kind != 1 || s.size == 0 || s.flags &&& 2 == 0 then continue
    let name := Relr.Elf.number b (Relr.Elf.number b 40 8 + 64*s.index) 4
    if let .ok n := Relr.Elf.Objects.nameAt b names name then
      if isUnwind n then return true
  return false

private def needsRuntimeObject (script compact : Bool) (b : ByteArray) : Bool :=
  match Relr.Elf.Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f =>
    (compact && script && scriptedFrames b f) || f.symbols.any (fun s => s.kind == 6) || f.sections.any fun s =>
      isTls s.flags || (compact && s.kind == Cfi.x86Unwind)

private inductive Mode where
  | ordinary | runtime
  | pic (options : Pic.Options)
  | combined (options : Pic.Options)
  | fixed (input : Static.Input)

private abbrev Input := (Request × Mode) ⊕ Arch.InputPlan

private def warnOrphans (j : Job) : IO Unit := do
  for x in j.options.orphans j.source.input j.parts do
    IO.eprintln s!"warning: orphan section {Relr.Dynamic.Script.spelling x} in input {x.file}"

private def readRequest (a : Arguments) (src : ScriptSource.State) (roots : ScriptRoots.Roots)
    (script : Option String) (target : Arch.Script.Target) (draft : Option ScriptPhdr.Draft) : IO Input := do
  let external := target.headers
  let opt := { a.options with
    script := script
    noteHeaders := draft.any fun d => d.decls.any (·.kind == 4)
    forced := a.options.forced.reverse
    definitions := a.options.definitions.reverse }
  let opt := ScriptRoots.applyRoots opt a.explicitEntry roots
  if src.files.isEmpty then throw (IO.userError usage)
  let inputs ← src.files.mapM (readBundle (opt.archiveMode == .gnu))
  let groups := inputs.foldr (bundle (opt.archiveMode == .gnu)) []
  let stages := groups.map stage
  let paths := ScriptSource.pathsOf src.files
  if let some first := Arch.firstObject stages then
    if src.machine.any (· != Relr.Elf.number first 18 2) then
      throw (IO.userError "script target disagrees with input machine")
    let arch := if first.size < 20 then none else
      match Relr.Elf.number first 18 2 with
      | 183 => some (if a.relax.getD true then AArch64.Relax.backend else AArch64.backend)
      | 243 => some RiscV.decoder
      | 21 => some PPC64.backend
      | 258 => some LoongArch.decoder
      | _ => none
    if a.fast && a.optimizeLayout then
      throw (IO.userError "--relax-fast conflicts with --optimize-layout")
    if a.fast && !arch.any (·.machine == 243) then
      throw (IO.userError "--relax-fast requires RISC-V")
    if a.optimizeLayout && !arch.any (·.machine == 243) then
      throw (IO.userError "--optimize-layout requires RISC-V")
    if let some arch := arch then
      let arch := if a.extend && arch.machine == 183 then {arch with extend := AArch64.control} else arch
      if a.pie then throw (IO.userError "-static-pie requires x86-64")
      if a.runtime then throw (IO.userError "--runtime requires x86-64")
      let opt ← IO.ofExcept (ScriptProvide.prepare symbol opt (ScriptProvide.architecture arch stages))
      let build := fun trial opt => do
        let (objects,opt) ← ScriptOrigins.architecture arch opt paths stages
        let arch ← if arch.machine == 243 then
          RiscV.choose objects (a.relax.getD true) (a.gp.getD false)
        else if a.gp.isSome then throw "gp relaxation requires RISC-V"
        else if arch.machine == 258 then LoongArch.choose objects (a.relax.getD true)
        else pure arch
        let arch := if a.fast then RiscV.Fast.wrap arch else arch
        let prepare := fun files => do
          let plan ← Arch.prepare arch files a.gc opt trial
          if arch.machine == 243 then
            if a.optimizeLayout then RiscV.LayoutSearch.prepare plan a.extend
            else if a.extend then RiscV.Expand.prepare plan else pure (RiscV.Returns.protect plan plan false)
          else if !a.extend then pure plan
          else if arch.machine == 183 then AArch64.Interior.prepare plan
          else Arch.BranchStub.prepare plan
        let base ← prepare objects
        target.words trial base (fun b => prepare (objects ++ [b]))
      let p ← IO.ofExcept (target.resolve opt build)
      if opt.orphanPolicy == some .warn then warnOrphans p.job
      return .inr p
  if a.extend then throw (IO.userError "--extend-branches requires AArch64, RISC-V, LoongArch64 or PowerPC64")
  if a.gp.isSome then throw (IO.userError "gp relaxation requires RISC-V")
  let picked := (Sequence.profileFiles opt {} stages).toOption
  let (opt,projected) ← IO.ofExcept (StaticInputs.project opt paths stages picked)
  let selected := projected <|> picked.map (fun p => p.files.map Prod.fst)
  if !a.pie && !a.runtime && script.isNone && draft.isNone &&
      selected.any StaticLower.needed then
    let x ← IO.ofExcept (StaticLower.lower opt (selected.getD []))
    let r : Request := ⟨x.files,[],a.gc,opt,.code⟩
    let s : Static.Input := ⟨r,x.stubs,a.relax.getD true⟩
    if opt.orphanPolicy == some .warn then warnOrphans (← IO.ofExcept (Static.prepare s)).placed.job
    return .inl (r,.fixed s)
  let effective := projected.map (fun files => [Sequence.Stage.required (files.map Whole.Input.object)])
  let pic := a.pie || selected.any (fun files => files.any Pic.usesGot)
  -- A script needs frame reservations up front. In an ordinary PIC
  -- layout defer the decision until the live code sections are known.
  let runtime := a.runtime || selected.any
    (fun files => files.any (needsRuntimeObject script.isSome (!pic || script.isSome)))
  let profile := if runtime && pic then ReadMode.picRuntime else
    if runtime then .runtime else if pic then .pic else .reference
  let opt ← IO.ofExcept (ScriptProvide.prepare symbol opt (ScriptProvide.ordinary (effective.getD stages) a.gc profile))
  let external := Overlay.headers opt external
  let runtimeView := Frames.Audit.Script.observe target.file
  let observe := if !opt.overlayMembers.isEmpty then decodedJob else if runtime then runtimeView else
    fun r => ScriptPhdr.ordinary draft r (match target.file with
      | some b => .audit b target.stripped
      | none => .ordinary)
  let lower := fun opt => do
    let r ← match projected with
      | none => ScriptOrigins.ordinary opt a.gc paths stages profile
      | some files => Sequence.lower opt a.gc files [] profile
    if pic then return r
    if runtime then
      return ← ScriptData.materialize 62 0 r.options external r (ScriptData.append r) runtimeView
    let r ← ScriptPhdr.Property.attach draft r
    ScriptData.prepare r external observe
  if pic then
    let opts : Pic.Options := { pie := a.pie, relax := a.relax.getD true, pack := a.pack }
    if runtime then
      -- A scripted runtime PIE is audited against its own plan.
      -- Recover its final assignments and any GOT range retry first.
      let size := if opts.pie && opt.script.isSome then none else external
      let (r,chosen) ← IO.ofExcept (Pic.Combined.scripted opt size lower opts)
      if opt.orphanPolicy == some .warn then warnOrphans (← IO.ofExcept (Pic.Combined.input r)).job
      return .inl (r,.combined chosen)
    let (r,opts) ← IO.ofExcept (show ResultOf (Request × Pic.Options) from do
      if opts.pie then
        if let some b := target.file then
          return (← Pic.Audit.scripted opt lower opts b target.stripped,opts)
      Pic.scripted opt external lower opts)
    if opt.orphanPolicy == some .warn then warnOrphans (← IO.ofExcept (Pic.input r))
    if a.gc && script.isNone && selected.any (fun fs => fs.any (needsRuntimeObject true true)) &&
        Pic.Combined.needsCompaction r then
      return .inl (r,.combined opts)
    return .inl (r,.pic opts)
  let r ← IO.ofExcept (ScriptSymbols.resolve opt external lower observe)
  if opt.orphanPolicy == some .warn then warnOrphans (← IO.ofExcept (observe r))
  return .inl (r,if runtime || Runtime.needsCompaction r then .runtime else .ordinary)

private def writeImage (name : String) (b : ByteArray) : IO Unit := do
  IO.FS.withFile name .writeNew fun f => f.write b
  IO.setAccessRights name {user := {read := true, write := true, execution := true}}

private def declaredStatic (draft : ScriptPhdr.Draft) (request : Request ⊕ Arch.InputPlan) (target : Arch.Script.Target)
    (checking : Bool) (name : String) (prior : Option String) : IO Unit := do
  let (j,machine,flags) ← IO.ofExcept (show ResultOf (Job × Nat × Nat) from do
    match request with
    | .inl r =>
      let view ← match target.file with
        | none => pure SectionBounds.View.ordinary
        | some b => do
          let _ ← EmptyArrays.audit r b target.stripped
          pure (.audit b target.stripped)
      return (← ScriptPhdr.ordinary (some draft) r view,62,0)
    | .inr p =>
      let j ← match target.file with
        | none => p.finish
        | some b => Prod.fst <$> Arch.audit p b target.stripped
      return (j,p.arch.machine,p.arch.flags))
  let spec ← IO.ofExcept (ScriptPhdr.describe draft j.options)
  if let some b := target.file then return ← IO.ofExcept (ScriptPhdr.audit spec j b)
  let spec := spec.locate (Packing.design j)
  if checking then
    unless ScriptPhdr.check spec j machine flags (← IO.FS.readBinFile name) do
      throw (IO.userError "image does not satisfy the declared layout")
    return
  let b ← LinkDelta.Frontend.materialize prior (.declared spec j machine flags)
  writeImage name b

private def declared (draft : ScriptPhdr.Draft) (request : Input) (target : Arch.Script.Target)
    (checking : Bool) (name : String) (prior : Option String) : IO Unit := do
  match request with
  | .inr p => declaredStatic draft (.inr p) target checking name prior
  | .inl (r,.ordinary) => declaredStatic draft (.inl r) target checking name prior
  | .inl (_,.pic _) | .inl (_,.combined _) | .inl (_,.fixed _) => throw (IO.userError "explicit PHDRS are unsupported for PIC links")
  | .inl (r,.runtime) =>
    let spec ← IO.ofExcept (ScriptPhdr.describe draft r.options true)
    if let some b := target.file then
      return ← IO.ofExcept (ScriptPhdr.Metadata.audit spec r b target.stripped)
    let (j,files) ← IO.ofExcept (Runtime.input r)
    let x ← IO.ofExcept (Runtime.ScriptFrames.reserve j files)
    if checking then
      unless ScriptPhdr.Metadata.check spec x (← IO.FS.readBinFile name) do
        throw (IO.userError "image does not satisfy the declared runtime layout")
      return
    let b ← LinkDelta.Frontend.materialize prior (.declaredRuntime spec x)
    writeImage name b

private def rom (xs : List Overlay.Spec) (request : Input) (target : Arch.Script.Target)
    (checking : Bool) (name : String) (prior : Option String) : IO Unit := do
  let .inl (r,.ordinary) := request
    | throw (IO.userError "OVERLAY requires the static x86-64 profile")
  let j ← IO.ofExcept (decodedJob r)
  if let some b := target.file then
    return ← IO.ofExcept (Overlay.audit xs j b target.stripped)
  let x ← IO.ofExcept (Overlay.prepare xs j)
  if checking then
    unless x.check (← IO.FS.readBinFile name) do
      throw (IO.userError "image does not satisfy the overlay layout")
    return
  writeImage name (← LinkDelta.Frontend.materialize prior (.overlay x))

def main (args : List String) : IO Unit := do
  let (prior,args) := match args with
    | "--repair"::previous::xs => (some previous,xs)
    | _ => (none,args)
  let mode :: name :: tail := args | throw (IO.userError usage)
  if prior.isSome && mode != "-o" then throw (IO.userError usage)
  unless ["-o","--check","--audit","--audit-stripped"].contains mode do throw (IO.userError usage)
  let candidate ← if mode.startsWith "--audit" then some <$> IO.FS.readBinFile name else pure none
  let target : Arch.Script.Target := ⟨candidate,mode == "--audit-stripped"⟩
  let a ← IO.ofExcept (parse {} tail)
  let (src,source) ← ScriptSource.read a.dirs.reverse a.items.reverse
  let (roots,source) ← IO.ofExcept (ScriptRoots.parse symbol source)
  let (source,inserts) ← IO.ofExcept (ScriptSource.combine source)
  let a := {a with options.inserts := inserts}
  let source := if source.isNone && a.options.orphanPolicy.any (· != .place) then
      some ScriptSource.standard else source
  let (source,overlays) ← IO.ofExcept (Overlay.extract source)
  let (script,draft) ← IO.ofExcept (ScriptPhdr.extract source candidate)
  if !overlays.isEmpty && draft.isSome then
    throw (IO.userError "explicit PHDRS are unsupported for overlay images")
  let a := {a with options.overlayMembers := Overlay.followers overlays}
  let mapped := draft.any fun d => d.decls.any (·.fileHdr)
  let request ← readRequest {a with options.declaredFileHdr := mapped} src roots script target draft
  if !overlays.isEmpty then return ← rom overlays request target (mode == "--check") name prior
  if let some d := draft then return ← declared d request target (mode == "--check") name prior
  match mode with
  | "-o" =>
    let b ← match request with
      | .inl (r,.pic opts) =>
        LinkDelta.materialize prior () Pic.Repair.repair Pic.Repair.fresh (opts,r)
      | .inl (r,.combined opts) =>
        LinkDelta.materialize prior () Pic.Combined.repair Pic.Combined.fresh (opts,r)
      | .inl (_,.fixed x) => do
        if prior.isSome then throw (IO.userError "--repair is unsupported for static images with library startup files")
        IO.ofExcept (Static.link x)
      | .inl (r,.runtime) => LinkDelta.Frontend.materialize prior (.regular r .runtime)
      | .inl (r,.ordinary) => LinkDelta.Frontend.materialize prior (.regular r .ordinary)
      | .inr x => LinkDelta.Frontend.materialize prior (.arch x)
    writeImage name b
  | "--check" =>
    let verify ← match request with
      | .inl (r,.pic opts) => pure (Pic.check opts r)
      | .inl (r,.combined opts) => pure (Pic.Combined.check opts r)
      | .inl (_,.fixed x) => pure (Static.check x)
      | .inl (r,.runtime) => pure (Runtime.check r)
      | .inl (r,.ordinary) => pure (Entities.check r)
      | .inr x => do pure (← IO.ofExcept x.image).check
    unless verify (← IO.FS.readBinFile name) do
      throw (IO.userError "image does not satisfy the reference layout")
  | _ =>
    let some b := candidate | throw (IO.userError usage)
    let stripped := mode == "--audit-stripped"
    match request with
    | .inl (_,.fixed _) =>
      throw (IO.userError "external static audit is unsupported with library startup files, use --check for the reference image")
    | .inl (r,.combined opts) =>
      if opts.pie && r.options.script.isSome then
        IO.ofExcept (Pic.Audit.runtimePie opts r b stripped)
      else
        throw (IO.userError "external runtime PIC audit is unsupported, use --check for the reference image")
    | .inl (r,.pic opts) =>
      -- PIE audits choose between the bootstrap and an external
      -- layout while resolving the script in readRequest.
      unless opts.pie do
        let _ ← IO.ofExcept (Pic.Fixed.audit r b opts.relax stripped)
        pure ()
    | .inl (r,profile) =>
      if let .runtime := profile then
        let _ ← IO.ofExcept (Frames.Audit.audit r b stripped)
        return ()
      let _ ← IO.ofExcept (EmptyArrays.audit r b stripped)
      pure ()
    | .inr p =>
      let _ ← IO.ofExcept (Arch.audit p b stripped)
      pure ()
