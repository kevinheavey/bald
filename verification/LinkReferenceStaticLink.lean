import LinkReferenceReader
import LinkReferenceRiscVLayout
import LinkReferenceRiscVFast
import LinkReferenceArchArchive
import LinkDeltaFrontendIO
import LinkReferenceAArch64Relax
import LinkReferenceLoongArch
import LinkReferencePPC64
import LinkReferenceAArch64Interior
import LinkReferenceBranchRange
import LinkPicRuntime
import LinkPicRepair
import LinkPicScript
import LinkReferenceSequence
import LinkStaticInputs
import LinkStaticImage
import LinkReferenceArchScript
import LinkReferenceScriptDataBounds
import LinkReferenceScriptProvide
import LinkReferenceScriptPhdrBounds
import LinkReferenceScriptPhdrRuntime
import LinkReferenceScriptProperty
import LinkReferenceOverlayImage
import LinkReferenceScriptRoots
import LinkReferenceScriptOrigins

/-! Links without a dynamic loader: static executables on every
supported machine and static PIEs on x86-64. -/
namespace LinkReference.StaticLink
open CoreLink (Disk)
open LinkObjects Command
open ScriptSource (Argument)

private inductive Bundle where
  | required (xs : List Whole.Input)
  | lazyRun (libs : List Archive)
  | group (libs : List Archive)
  | mixed (items : List (Sequence.Tree Sequence.Item))

private def readItem [Disk m] (name : String) (whole : Bool) : m Sequence.Item := do
  match ← openInput name whole with
  | .object b => return .required (.object b)
  | .shared _ =>
    Disk.fail s!"{name} is a shared library, which needs -pie or -shared"
  | .archive a => return if whole then .required (.archive a) else .library a

mutual
private def readTree [Disk m] : Argument → m (Sequence.Tree Sequence.Item)
  | .file name flags => return .leaf (← readItem name flags.whole)
  | .group xs => return .group (← readTrees xs)
private def readTrees [Disk m] : List Argument → m (List (Sequence.Tree Sequence.Item))
  | [] => return []
  | x::xs => return (← readTree x)::(← readTrees xs)
end

/-- A joint search settles the first pending request from any library.
GNU mode instead finishes a pass over the group before it starts again. -/
private def readBundle [Disk m] (gnu : Bool) : Argument → m Bundle
  | .file name flags => do
    match ← readItem name flags.whole with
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

inductive Mode where
  | ordinary | runtime
  | pic (options : Pic.Options)
  | combined (options : Pic.Options)
  | fixed (input : Static.Input)

abbrev Input := (Request × Mode) ⊕ Arch.InputPlan

private def orphans (opt : LinkOptions) (job : Unit → ResultOf LinkObjects.Job) :
    ResultOf (List String) := do
  if opt.orphanPolicy != some .warn then return []
  let j ← job ()
  return (j.options.orphans j.source.input j.parts).map fun x =>
    s!"orphan section {Relr.Dynamic.Script.spelling x} in input {x.file}"

/-- What a placement script measures: the sizes of contributions and
headers, and linker-defined addresses. The defaults are those of the
link itself. An audit measures an existing image instead. -/
structure View where
  file : Option ByteArray := none
  arch : Arch.Script.Target := {}
  bounds : SectionBounds.View := .ordinary
  runtime : Request → ResultOf LinkObjects.Job := Runtime.observe
  /-- How a static PIE settles its script. -/
  pie : LinkOptions → (LinkOptions → ResultOf Request) → Pic.Options →
      ResultOf (Request × Pic.Options) := fun opt lower opts => Pic.scripted opt none lower opts

/-- Stages 2 to 4 for inputs that have been read. The result includes
any warnings. -/
private def settle (a : Command.Job) (src : ScriptSource.State) (inputs : List Bundle)
    (roots : ScriptRoots.Roots) (script : Option String) (view : View)
    (draft : Option ScriptPhdr.Draft) : ResultOf (Input × List String) := do
  let external := view.arch.headers
  let opt := { a.options with
    script := script
    noteHeaders := draft.any fun d => d.decls.any (·.kind == 4) }
  let opt := ScriptRoots.applyRoots opt a.explicitEntry roots
  let pie := a.kind == .staticPie
  let edits := a.relaxation
  let groups := inputs.foldr (bundle (opt.archiveMode == .gnu)) []
  let stages := groups.map stage
  let paths := ScriptSource.pathsOf src.files
  if let some first := Arch.firstObject stages then
    if src.machine.any (· != Relr.Elf.number first 18 2) then
      throw "requested target disagrees with input machine"
    let arch := if first.size < 20 then none else
      match Relr.Elf.number first 18 2 with
      | 183 => some (if edits.relax.getD true then AArch64.Relax.backend else AArch64.backend)
      | 243 => some RiscV.decoder
      | 21 => some PPC64.backend
      | 258 => some LoongArch.decoder
      | _ => none
    if edits.fast && edits.optimizeLayout then
      throw "--relax-fast conflicts with --optimize-layout"
    if edits.fast && !arch.any (·.machine == 243) then
      throw "--relax-fast requires RISC-V"
    if edits.optimizeLayout && !arch.any (·.machine == 243) then
      throw "--optimize-layout requires RISC-V"
    if let some arch := arch then
      let arch := if edits.extendBranches && arch.machine == 183 then {arch with extend := AArch64.control} else arch
      if pie then throw "-static-pie requires x86-64"
      if a.frameHeader then throw "--eh-frame-hdr requires x86-64"
      let opt ← (ScriptProvide.prepare symbol opt (ScriptProvide.architecture arch stages))
      let build := fun trial opt => do
        let (objects,opt) ← ScriptOrigins.architecture arch opt paths stages
        let arch ← if arch.machine == 243 then
          RiscV.choose objects (edits.relax.getD true) (edits.gp.getD false)
        else if edits.gp.isSome then throw "gp relaxation requires RISC-V"
        else if arch.machine == 258 then LoongArch.choose objects (edits.relax.getD true)
        else pure arch
        let arch := if edits.fast then RiscV.Fast.wrap arch else arch
        let prepare := fun files => do
          let plan ← Arch.prepare arch files a.gc opt trial
          if arch.machine == 243 then
            if edits.optimizeLayout then RiscV.LayoutSearch.prepare plan edits.extendBranches
            else if edits.extendBranches then RiscV.Expand.prepare plan else pure (RiscV.Returns.protect plan plan false)
          else if !edits.extendBranches then pure plan
          else if arch.machine == 183 then AArch64.Interior.prepare plan
          else Arch.BranchStub.prepare plan
        let base ← prepare objects
        view.arch.words trial base (fun b => prepare (objects ++ [b]))
      let p ← (view.arch.resolve opt build)
      return (.inr p,← orphans opt fun _ => pure p.job)
  if edits.extendBranches then throw "--extend-branches requires AArch64, RISC-V, LoongArch64 or PowerPC64"
  if edits.gp.isSome then throw "gp relaxation requires RISC-V"
  let picked := (Sequence.profileFiles opt {} stages).toOption
  let (opt,projected) ← (StaticInputs.project opt paths stages picked)
  let selected := projected <|> picked.map (fun p => p.files.map Prod.fst)
  if !pie && script.isNone && draft.isNone &&
      selected.any (StaticLower.needed · a.frameHeader) then
    let x ← StaticLower.lower opt (selected.getD [])
    let r : Request := ⟨x.files,[],a.gc,opt,.code⟩
    let s : Static.Input := ⟨r,x.stubs,edits.relax.getD true⟩
    let warnings ← orphans opt fun _ => return (← Static.prepare s).placed.job
    return (.inl (r,.fixed s),if a.frameHeader then
      "--eh-frame-hdr is not supported with library startup files, so the output has no unwind index"::warnings
      else warnings)
  let effective := projected.map (fun files => [Sequence.Stage.required (files.map Whole.Input.object)])
  let pic := pie || selected.any (fun files => files.any Pic.usesGot)
  -- A script needs frame reservations up front. In an ordinary PIC
  -- layout defer the decision until the live code sections are known.
  let runtime := a.frameHeader || selected.any
    (fun files => files.any (needsRuntimeObject script.isSome (!pic || script.isSome)))
  let profile := if runtime && pic then ReadMode.picRuntime else
    if runtime then .runtime else if pic then .pic else .reference
  let opt ← (ScriptProvide.prepare symbol opt (ScriptProvide.ordinary (effective.getD stages) a.gc profile))
  let external := Overlay.headers opt external
  let observe := if !opt.overlayMembers.isEmpty then decodedJob else if runtime then view.runtime else
    fun r => ScriptPhdr.ordinary draft r view.bounds
  let lower := fun opt => do
    let r ← match projected with
      | none => ScriptOrigins.ordinary opt a.gc paths stages profile
      | some files => Sequence.lower opt a.gc files [] profile
    if pic then return r
    if runtime then
      return ← ScriptData.materialize 62 0 r.options external r (ScriptData.append r) view.runtime
    let r ← ScriptPhdr.Property.attach draft r
    ScriptData.prepare r external observe
  if pic then
    let opts : Pic.Options := { pie := pie, relax := edits.relax.getD true, pack := a.packRelative.getD true }
    if runtime then
      -- A scripted runtime PIE is audited against its own plan.
      -- Recover its final assignments and any GOT range retry first.
      let size := if opts.pie && opt.script.isSome then none else external
      let (r,chosen) ← (Pic.Combined.scripted opt size lower opts)
      return (.inl (r,.combined chosen),← orphans opt fun _ => return (← Pic.Combined.input r).job)
    let (r,opts) ←
      (if opts.pie then view.pie opt lower opts else Pic.scripted opt external lower opts)
    let warnings ← orphans opt fun _ => Pic.input r
    if a.gc && script.isNone && selected.any (fun fs => fs.any (needsRuntimeObject true true)) &&
        Pic.Combined.needsCompaction r then
      return (.inl (r,.combined opts),warnings)
    return (.inl (r,.pic opts),warnings)
  let r ← (ScriptSymbols.resolve opt external lower observe)
  let warnings ← orphans opt fun _ => observe r
  return (.inl (r,if runtime || Runtime.needsCompaction r then .runtime else .ordinary),warnings)

/-- Stages 1 to 4 for one job. -/
structure Plan where
  input : Input
  draft : Option ScriptPhdr.Draft
  overlays : List Overlay.Spec
  warnings : List String

/-- Options that need a dynamic loader or belong to one provider ABI. -/
private def dynamicOnly := ["--default-version","--host","--rust-std","--glibc","--runtime-library",
  "--strip-all"]

def plan [Disk m] (job : Command.Job) (view : View := {}) : m Plan := do
  Disk.lift (job.refuse (dynamicOnly ++ Command.loaderSettings))
  let (src,source) ← job.read
  let (roots,source) ← Disk.lift (ScriptRoots.parse symbol source)
  let (source,inserts) ← Disk.lift (ScriptSource.combine source)
  let job := {job with options.inserts := inserts}
  let source := if source.isNone && job.options.orphanPolicy.any (· != .place) then
      some ScriptSource.standard else source
  let (source,overlays) ← Disk.lift (Overlay.extract source)
  let (script,draft) ← Disk.lift (ScriptPhdr.extract source view.file)
  if !overlays.isEmpty && draft.isSome then
    Disk.fail "explicit PHDRS are unsupported for overlay images"
  let mapped := draft.any fun d => d.decls.any (·.fileHdr)
  let job := {job with
    options.overlayMembers := Overlay.followers overlays, options.declaredFileHdr := mapped}
  if src.files.isEmpty then Disk.fail ("no input files\n" ++ usage)
  let inputs ← src.files.mapM (readBundle (job.options.archiveMode == .gnu))
  let (input,warnings) ← Disk.lift (settle job src inputs roots script view draft)
  let warnings := if job.loading.buildId then
      "--build-id is not supported for a static executable, so the output has no build ID"::warnings
    else warnings
  return {input,draft,overlays,warnings}

/-- What the writers of stages 5 and 6 accept. -/
inductive Target where
  | image (command : LinkDelta.Frontend.Command)
  | pic (options : Pic.Options) (request : Request)
  | combined (options : Pic.Options) (request : Request)
  | fixed (input : Static.Input)

def overlay (input : Input) : ResultOf LinkObjects.Job := do
  let .inl (r,.ordinary) := input | throw "OVERLAY requires the static x86-64 profile"
  decodedJob r

private def declared (draft : ScriptPhdr.Draft) : Input → ResultOf Target
  | .inl (r,.ordinary) => do
    let j ← ScriptPhdr.ordinary (some draft) r .ordinary
    fixed j 62 0
  | .inr p => do
    let j ← p.finish
    fixed j p.arch.machine p.arch.flags
  | .inl (_,.pic _) | .inl (_,.combined _) | .inl (_,.fixed _) => throw "explicit PHDRS are unsupported for PIC links"
  | .inl (r,.runtime) => do
    let spec ← ScriptPhdr.describe draft r.options true
    let (j,files) ← Runtime.input r
    return .image (.declaredRuntime spec (← Runtime.ScriptFrames.reserve j files))
where
  fixed (j : LinkObjects.Job) (machine flags : Nat) : ResultOf Target := do
    let spec ← ScriptPhdr.describe draft j.options
    return .image (.declared (spec.locate (Packing.design j)) j machine flags)

def Plan.target (p : Plan) : ResultOf Target := do
  if !p.overlays.isEmpty then
    return .image (.overlay (← Overlay.prepare p.overlays (← overlay p.input)))
  if let some draft := p.draft then return ← declared draft p.input
  match p.input with
  | .inl (r,.pic opts) => return .pic opts r
  | .inl (r,.combined opts) => return .combined opts r
  | .inl (_,.fixed x) => return .fixed x
  | .inl (r,.runtime) => return .image (.regular r .runtime)
  | .inl (r,.ordinary) => return .image (.regular r .ordinary)
  | .inr x => return .image (.arch x)

def Target.write (prior : Option String) : Target → IO ByteArray
  | .image x => LinkDelta.Frontend.materialize prior x
  | .pic opts r => LinkDelta.materialize prior () Pic.Repair.repair Pic.Repair.fresh (opts,r)
  | .combined opts r => LinkDelta.materialize prior () Pic.Combined.repair Pic.Combined.fresh (opts,r)
  | .fixed x => do
    if prior.isSome then throw (IO.userError "--repair is unsupported for static images with library startup files")
    IO.ofExcept (Static.link x)

/-- The complete output, written from nothing. -/
def Target.fresh : Target → ResultOf ByteArray
  | .image x => LinkDelta.Frontend.fresh x
  | .pic opts r => Pic.Repair.fresh (opts,r)
  | .combined opts r => Pic.Combined.fresh (opts,r)
  | .fixed x => Static.link x

theorem Target.write_none (t : Target) : t.write none = IO.ofExcept t.fresh := by
  cases t <;> rfl

end LinkReference.StaticLink
