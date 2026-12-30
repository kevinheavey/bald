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
import LinkReferenceOverlayArch
import LinkReferenceScriptRoots
import LinkReferenceScriptOrigins
import LinkIdenticalFiles
import LinkRelocatableFiles
import SystemLinkInput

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

/-- Read the inputs while the finishing stage edits them. Without options
they stay as they are. -/
private abbrev Reading (m : Type → Type) := StateT LinkFinish.Inputs m

private def edit [Disk m] (x : LinkFinish.Edit α) : Reading m α := fun s => Disk.lift (x.run s)

private def readItem [Disk m] (o : Option LinkFinish.Options) (name : String) (whole : Bool) :
    Reading m Sequence.Item := do
  match ← openInput (m := m) name whole with
  | .object b => return .required (.object (← o.elim (pure b) fun o => edit (o.file name b)))
  | .shared _ =>
    Disk.fail (m := m) s!"{name} is a shared library, which needs -pie or -shared"
  | .archive a =>
    let a ← o.elim (pure a) fun o => edit (o.archive name a)
    return if whole then .required (.archive a) else .library a

/-- Refuse a run of objects between --start-lib and --end-lib that does not fit into an archive.
Bald's inputs are defined by this archive, so the finishing stage must not be what makes it fit. -/
def gathered [Disk m] : List Argument → m Unit
  | [] => pure ()
  | .lib xs :: rest => do
    let members ← (ScriptSource.filesOf xs).mapM fun (name,_) => do
      match ← openInput (m := m) name false with
      | .object b => return (name,b)
      | _ => Disk.fail (m := m) s!"{name}: expected only objects between --start-lib and --end-lib"
    let _ ← Disk.lift (m := m) (LinkEdit.Archives.collect members)
    gathered rest
  | _ :: rest => gathered rest

/-- The objects between --start-lib and --end-lib. -/
private def readLibrary [Disk m] (o : Option LinkFinish.Options) (xs : List Argument) : Reading m Archive := do
  let members ← (ScriptSource.filesOf xs).mapM fun (name,_) => do
    match ← openInput (m := m) name false with
    | .object b => return (name,← o.elim (pure b) fun o => edit (o.file name b))
    | _ => Disk.fail (m := m) s!"{name}: expected only objects between --start-lib and --end-lib"
  return .regular (← Disk.lift (m := m) (LinkEdit.Archives.collect members))

mutual
private def readTree [Disk m] (o : Option LinkFinish.Options) : Argument → Reading m (Sequence.Tree Sequence.Item)
  | .file name flags => return .leaf (← readItem o name flags.whole)
  | .lib xs => return .leaf (.library (← readLibrary o xs))
  | .group xs => return .group (← readTrees o xs)
private def readTrees [Disk m] (o : Option LinkFinish.Options) :
    List Argument → Reading m (List (Sequence.Tree Sequence.Item))
  | [] => return []
  | x::xs => return (← readTree o x)::(← readTrees o xs)
end

/-- A joint search settles the first pending request from any library.
GNU mode instead finishes a pass over the group before it starts again. -/
private def readBundle [Disk m] (o : Option LinkFinish.Options) (gnu : Bool) : Argument → Reading m Bundle
  | .file name flags => do
    match ← readItem o name flags.whole with
    | .required x => return .required [x]
    | .library a => return .lazyRun [a]
  | .lib xs => return .lazyRun [← readLibrary o xs]
  | .group xs => do
    let trees ← readTrees o xs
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

private def stagesOf (gnu : Bool) (inputs : List Bundle) : List Sequence.Stage :=
  (inputs.foldr (bundle gnu) []).map stage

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
  /-- An image to audit has no tables of the finishing stage. -/
  finish : Bool := true
  file : Option ByteArray := none
  arch : Arch.Script.Target := {}
  bounds : SectionBounds.View := .ordinary
  runtime : Request → ResultOf LinkObjects.Job := Runtime.observe
  /-- How a static PIE settles its script. -/
  pie : LinkOptions → (LinkOptions → ResultOf Request) → Pic.Options →
      ResultOf (Request × Pic.Options) := fun opt lower opts => Pic.scripted opt none lower opts

/-- Stages 2 to 4 for inputs that have been read. The result includes
any warnings. -/
private def settle (a : Command.Job) (src : ScriptSource.State) (stages : List Sequence.Stage) (paths : List String)
    (roots : ScriptRoots.Roots) (script : Option String) (view : View)
    (draft : Option ScriptPhdr.Draft) : ResultOf (Input × List String × List Nat) := do
  let external := view.arch.headers
  let opt := { a.options with
    script := script
    noteHeaders := draft.any fun d => d.decls.any (·.kind == 4) }
  let opt := ScriptRoots.applyRoots opt a.explicitEntry roots
  let pie := a.kind == .staticPie
  let edits := a.relaxation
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
        let arch ← if !opt.overlayMembers.isEmpty then Overlay.fixed arch objects
        else if arch.machine == 243 then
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
        (Overlay.target opt view.arch).words trial base (fun b => prepare (objects ++ [b]))
      let p ← ((Overlay.target opt view.arch).resolve opt build)
      return (.inr p,← orphans opt fun _ => pure p.job,[])
  if edits.extendBranches then throw "--extend-branches requires AArch64, RISC-V, LoongArch64 or PowerPC64"
  if edits.gp.isSome then throw "gp relaxation requires RISC-V"
  let picked := (Sequence.profileFiles opt {} stages).toOption
  let named := (picked.map (·.named)).getD []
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
      else warnings,named)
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
      return (.inl (r,.combined chosen),← orphans opt fun _ => return (← Pic.Combined.input r).job,named)
    let (r,opts) ←
      (if opts.pie then view.pie opt lower opts else Pic.scripted opt external lower opts)
    let warnings ← orphans opt fun _ => Pic.input r
    if a.gc && script.isNone && selected.any (fun fs => fs.any (needsRuntimeObject true true)) &&
        Pic.Combined.needsCompaction r then
      return (.inl (r,.combined opts),warnings,named)
    return (.inl (r,.pic opts),warnings,named)
  let r ← (ScriptSymbols.resolve opt external lower observe)
  let warnings ← orphans opt fun _ => observe r
  return (.inl (r,if runtime || Runtime.needsCompaction r then .runtime else .ordinary),warnings,named)

/-- Stages 1 to 4 for one job. -/
structure Plan where
  input : Input
  draft : Option ScriptPhdr.Draft
  overlays : List Overlay.Spec
  stage : LinkFinish.Stage
  notes : Notes

/-- The inputs after archive selection, with a name for each. -/
private def selected (opt : LinkOptions) (known : LinkFinish.Inputs) (inputs : List Bundle) :
    ResultOf (List ByteArray × (ByteArray → String)) := do
  let picked ← Sequence.profileFiles opt {} (stagesOf (opt.archiveMode == .gnu) inputs)
  return (picked.files.map Prod.fst,fun b => known.names.getD b "input")

/-- Select the inputs and fold them. The folded files replace the command
line, and get their markers now. -/
private def fold (a : Command.Job) (all : Bool) (known : LinkFinish.Inputs) (inputs : List Bundle) :
    ResultOf (LinkFinish.Inputs × List (String × ByteArray) × String) := do
  let (files,name) ← selected a.options known inputs
  let fixed := a.options.definitions.map fun d => ⟨(d.name.bytes.map Nat.toUInt8).toArray⟩
  let (files,report) ← LinkIdentical.link a.finish all false fixed name files
  let o := LinkIdentical.remaining a.finish
  let (files,known) ← (files.toList.mapM fun (name,b) => return (name,← o.file name b) : LinkFinish.Edit _).run {}
  return (known,files,report)

/-- The last --defsym of a name counts, in GNU ld and LLD. -/
def lasting : List Assignment → List Assignment
  | [] => []
  | a::rest => if rest.any (·.name.bytes == a.name.bytes) then lasting rest else a::lasting rest

theorem lasting_names {as : List Assignment} {n : List Nat} : (∃ a ∈ lasting as, a.name.bytes = n) ↔ ∃ a ∈ as, a.name.bytes = n := by
  induction as with
  | nil => simp [lasting]
  | cons a rest ih =>
    unfold lasting
    split
    · next again =>
      rw [ih]
      obtain ⟨b,mem,same⟩ := List.any_eq_true.mp again
      constructor
      · rintro ⟨x,m,e⟩; exact ⟨x,List.mem_cons_of_mem _ m,e⟩
      · rintro ⟨x,m,e⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨b,mem,(beq_iff_eq.mp same).trans e⟩
        · exact ⟨x,m,e⟩
    · simp only [List.mem_cons,exists_eq_or_imp,ih]

/-- So no name has two values. -/
theorem lasting_once (as : List Assignment) : ((lasting as).map (·.name.bytes)).Nodup := by
  induction as with
  | nil => simp [lasting]
  | cons a rest ih =>
    unfold lasting
    split
    · exact ih
    · next last =>
      rw [List.map_cons,List.nodup_cons]
      refine ⟨fun m => ?_,ih⟩
      obtain ⟨b,mb,same⟩ := List.mem_map.mp m
      obtain ⟨c,mc,same'⟩ := lasting_names.mp ⟨b,mb,same⟩
      exact last (List.any_eq_true.mpr ⟨c,mc,by simp [same']⟩)

/-- What stays is the last one. -/
theorem lasting_last {as : List Assignment} {a : Assignment} (mem : a ∈ lasting as) :
    ∃ before after, as = before ++ a::after ∧ ∀ b ∈ after, b.name.bytes ≠ a.name.bytes := by
  induction as with
  | nil => simp [lasting] at mem
  | cons x rest ih =>
    unfold lasting at mem
    split at mem
    · obtain ⟨before,after,rfl,no⟩ := ih mem
      exact ⟨x::before,after,rfl,no⟩
    · next last =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨[],rest,rfl,fun b m same => last (List.any_eq_true.mpr ⟨b,m,by simp [same]⟩)⟩
      · obtain ⟨before,after,rfl,no⟩ := ih mem
        exact ⟨x::before,after,rfl,no⟩

def plan [Disk m] (job : Command.Job) (view : View := {}) : m Plan := do
  Disk.lift (job.refuse Command.loaderSettings)
  if let some d := job.loading.definitions.find? (·.target.isSome) then
    Disk.fail s!"--defsym {d.name} needs a number for {job.kind.describe}"
  let (src,source) ← job.read
  gathered src.files
  let job := {job with options.definitions := lasting job.options.definitions, options.sharedCode := job.sharesCode}
  let finishing := if view.finish then some job.finish else none
  if source.isSome && (finishing.bind (·.icf)).isSome then Disk.fail "linker scripts are unsupported with --icf"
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
  let gnu := job.options.archiveMode == .gnu
  let (inputs,known) ← (src.files.mapM (readBundle finishing gnu)).run {}
  let paths := ScriptSource.pathsOf src.files
  let (inputs,paths,known,report) ← match finishing.bind (·.icf) with
    | none => pure (inputs,paths,known,"")
    | some all => do
      let (known,files,report) ← Disk.lift (fold job all known inputs)
      pure ([.required (files.map fun (_,b) => .object b)],files.map Prod.fst,known,report)
  -- The build ID note follows every command-line input.
  let note ← match finishing with
    | none => pure none
    | some o => Disk.lift (known.note o)
  let inputs := inputs ++ note.toList.map fun b => .required [.object b]
  let paths := paths ++ note.toList.map fun _ => "<build-id>"
  let (input,warnings,named) ← Disk.lift (settle job src (stagesOf gnu inputs) paths roots script view draft)
  return {
    input, draft, overlays
    stage := (finishing.map known.stage).getD {}
    notes := {warnings, report, named, files := src.scripts.toList ++ ScriptSource.pathsOf src.files}}

/-- What the writers of stages 5 and 6 accept. -/
inductive Target where
  | image (command : LinkDelta.Frontend.Command)
  | pic (options : Pic.Options) (request : Request)
  | combined (options : Pic.Options) (request : Request)
  | fixed (input : Static.Input)
  /-- The output of -r, which has no layout. -/
  | object (file : ByteArray)

/-- The job of a ROM image, with its machine and ELF flags. -/
def overlay : Input → ResultOf (LinkObjects.Job × Nat × Nat)
  | .inl (r,.ordinary) => return (← decodedJob r,62,0)
  | .inr p => return (← Overlay.finish p,p.arch.machine,p.arch.flags)
  | .inl _ => throw "OVERLAY cannot hold a program with thread-local storage, unwind records or a GOT"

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
    let (j,machine,flags) ← overlay p.input
    return .image (.overlay (← Overlay.prepare p.overlays j machine flags))
  if let some draft := p.draft then return ← declared draft p.input
  match p.input with
  | .inl (r,.pic opts) => return .pic opts r
  | .inl (r,.combined opts) => return .combined opts r
  | .inl (_,.fixed x) => return .fixed x
  | .inl (r,.runtime) => return .image (.regular r .runtime)
  | .inl (r,.ordinary) => return .image (.regular r .ordinary)
  | .inr x => return .image (.arch x)

/-- The objects that `-r` combines, in order, with a name for each. Layout and
run-time options do not apply. The entry point selects no archive members
unless it was named. `pick` can choose the members in place of the usual search. -/
def _root_.LinkReference.Command.Job.members [Disk m] (job : Command.Job)
    (pick : Option (LinkOptions → List (Sequence.Tree Sequence.Item) → ResultOf (List ByteArray)) := none) :
    m (List ByteArray × (ByteArray → String) × Notes) := do
  Disk.lift (job.refuse (Command.loaderSettings.filter (!["--unique","--package-metadata","--version-exports-section","--noinhibit-exec","--noinhibit_exec","--error-execstack","--error-rwx-segments"].contains ·)))
  let (src,source) ← job.read
  if source.isSome then Disk.fail "linker scripts are unsupported with -r"
  if job.kind != .executable then Disk.fail "-r and -static-pie may not be used together"
  if job.gc then Disk.fail "--gc-sections is unsupported with -r"
  if !job.loading.definitions.isEmpty then Disk.fail "--defsym is unsupported with -r"
  if src.files.isEmpty then Disk.fail ("no input files\n" ++ usage)
  let opt := if job.explicitEntry then job.options else
    {job.options with start := ⟨[1],by simp,by simp,by simp⟩}
  let notes : Notes := {files := src.scripts.toList ++ ScriptSource.pathsOf src.files}
  if let some pick := pick then
    let (items,known) ← (readTrees (some job.finish) src.files).run {}
    return (← Disk.lift (pick opt items),fun b => known.names.getD b "input",notes)
  let (inputs,known) ← (src.files.mapM (readBundle (some job.finish) (opt.archiveMode == .gnu))).run {}
  let (files,name) ← Disk.lift (selected opt known inputs)
  return (files,name,notes)

/-- None of these objects asks for an executable stack. -/
def stackless [Disk m] (name : ByteArray → String) : List ByteArray → m Unit
  | [] => pure ()
  | b::rest => do
    if (← Disk.lift (SystemLink.ObjectFile.read (name b) b)).execStack then
      Disk.fail s!"{name b} requires an executable stack, which --error-execstack forbids"
    stackless name rest

/-- `-r` writes an object. -/
def join [Disk m] (job : Command.Job) : m (Target × Notes) := do
  let (files,name,notes) ← job.members
  stackless name (if job.reports.strictStack && !job.stacked then files else [])
  -- LLD leaves the note to the final link.
  let o := if job.options.flavor == some .lld then {job.finish with package := none} else job.finish
  return (.object (← Disk.lift (LinkRelocatable.run o name files)),notes)

/-- The note for the build ID is still the last input. The claims about Bald tell it from the inputs of the command by this place. -/
def Target.noted (o : LinkFinish.Options) : Target → ResultOf Unit
  | .image (.regular r _) => match o.buildId with
    | some id => Relr.Elf.need (r.options.script.isSome || (r.archives.isEmpty && r.regular.getLast?.any (LinkFinish.noteReads · id.size)))
        "--build-id needs an input object"
    | none => .ok ()
  | _ => .ok ()

/-- This image is for x86-64, so `-m` cannot name another machine. Other machines have their own kind. -/
def Target.native (machine : Option Nat) : Target → ResultOf Unit
  | .image (.regular ..) => Relr.Elf.need (machine.all (· == 62)) "-m names another machine than the inputs"
  | _ => .ok ()

/-- No name has two values from the command. `lasting` left one for each, but a symbol version can make two names equal. -/
def Target.once : Target → ResultOf Unit
  | .image (.regular r _) => Relr.Elf.need (decide (r.options.definitions.map (·.name.bytes)).Nodup) "--defsym defines a name twice"
  | _ => .ok ()

/-- Stages 1 to 4 and the plan of the last one. -/
def prepare [Disk m] (job : Command.Job) : m (Target × LinkFinish.Stage × Notes) := do
  if job.finish.relocatable then
    let (t,notes) ← join job
    return (t,{},notes)
  let p ← plan job
  let t ← Disk.lift p.target
  Disk.lift (do t.noted job.finish; t.native job.machine; t.once)
  return (t,p.stage,p.notes)

/-- The complete output, written from nothing. -/
def Target.fresh : Target → ResultOf ByteArray
  | .image x => LinkDelta.Frontend.fresh x
  | .pic opts r => Pic.Repair.fresh (opts,r)
  | .combined opts r => Pic.Combined.fresh (opts,r)
  | .fixed x => Static.link x
  | .object b => .ok b

abbrev Finish := ByteArray → ResultOf LinkFinish.Outcome

/-- Update a previous file and finish it again. The report counts the
stores in the loaded part, and one more if the rest has to change. -/
def repaired (prior : String) (initial : C) (writer : LinkDelta.Repair C E) (e : E) (finish : Finish) :
    IO LinkFinish.Outcome := do
  let b ← IO.FS.readBinFile prior
  let update := fun old => IO.ofExcept (writer ⟨some old,initial⟩ e)
  let u ← update b
  let x ← IO.ofExcept (finish u.file)
  let count ← match x.result with
    | none => pure u.patch.writes.length
    | some r => do
      let loaded ← update (r.reopen u.file b)
      pure (loaded.patch.writes.length + if r.sameMetadata b then 0 else 1)
  IO.println s!"Repaired {b.size} -> {x.file.size} bytes with {count} stores."
  return x

def Target.repair (prior : String) (finish : Finish) : Target → IO LinkFinish.Outcome
  | .image x => repaired prior [] (fun s => LinkDelta.Frontend.repair s []) x finish
  | .pic opts r => repaired prior () Pic.Repair.repair (opts,r) finish
  | .combined opts r => repaired prior () Pic.Combined.repair (opts,r) finish
  | .fixed _ => throw (IO.userError "--repair is unsupported for static images with library startup files")
  | .object _ => throw (IO.userError "--repair is unsupported with -r")

end LinkReference.StaticLink
