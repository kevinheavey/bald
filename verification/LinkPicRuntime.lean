import LinkPicScript
import LinkPicRepair
import LinkReferenceRuntimeImage
import LinkReferenceScriptCombine

/-! Combine x86-64 GOT lowering with local-exec TLS and the compacted
unwind index. Use the runtime script planner for the default anchors
as well as for a user-specified SECTIONS layout. -/
namespace LinkReference.Pic.Combined
open LinkObjects LinkPlan Relr.Elf LinkReference.Runtime Relr.Dynamic.TlsLayout

/-- Preserve the ordinary audit path if all frame targets are still
present. A mixed section needs record-level GC and a new index. -/
def needsCompaction (r : Request) : Bool := Id.run do
  if !r.gc then return false
  let .ok ms := archiveGroup r.regular.length r.archives .picRuntime | return false
  let .ok j := parseWith r.regular ms true r.options .picRuntime | return false
  let ids := j.parts.map (·.block.id)
  return j.parts.any fun p => p.block.unwind && p.block.sites.any fun a =>
    (a.key.bind (LinkResolve.lookup j.source.input)).any fun d => !ids.contains d.sectionId

def input (r : Request) : ResultOf ScriptFrames.Input := do
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let ms ← archiveGroup r.regular.length r.archives .picRuntime
  let files := r.regular ++ ms
  let rules := Packing.ScriptLayout.rules r.options
  Sequence.inspectAll rules r.regular
  let j ← parseWith r.regular ms r.gc r.options .picRuntime
  Sequence.inspectAll rules (selectedMembers r.regular.length ms j.source.input)
  checkTypes files j.source.input
  need (j.parts.any fun p => p.block.id == j.start.sectionId && partPermissions p == 5 &&
    !p.zeroFill && j.start.value < p.size) "invalid executable entry"
  need (!j.parts.any (·.note)) "ordinary notes require the plain PIC layout"
  ScriptFrames.reserve j files

structure Stage where
  job : Job
  plan : Packing.Plan job.parts
  sizes : Sizes

/-- The GOT, frame reservations and dynamic tables are all real inputs
to the script solver. TLS offsets are applied only after this pass. -/
def stage (opts : Options) (j : Job) (sizes : Sizes) : ResultOf Stage := do
  let raw := if opts.pie then extend j opts.relax ⟨sizes,j.options.script⟩ else withGot j opts.relax
  let aux := Packing.ScriptLayout.auxiliary raw.parts
  let src := j.options.script.getD ScriptSource.standard
  let text ← if opts.pie then PieScript.resolveHeaders raw src aux else PieScript.complete raw src
  let out := {raw with options := {raw.options with script := some text}}
  let some p := Packing.ScriptLayout.plan text out (aux + opts.pie.toNat)
    | throw "unsupported runtime PIC layout"
  return ⟨out,p,sizes⟩

def settle (opts : Options) (j : Job) : Nat → Sizes → ResultOf Stage
  | 0,_ => throw "unstable runtime PIE relocation size"
  | fuel+1,sizes => do
    let s ← stage opts j sizes
    if !opts.pie then return s
    let next := measure j (Scripted.layout s.job s.plan) opts.relax opts.pack
    if next == sizes then return s
    settle opts j fuel next

def place (opts : Options) (j : Job) : ResultOf Stage := do
  let reserved := reservedInput j
  need (!opts.pie || reserved.isNone) ("reserved runtime PIE section " ++ reserved.getD "")
  let sizes := if opts.pie then measure j (layout (withGot j opts.relax)) opts.relax opts.pack
    else ⟨0,0⟩
  settle opts j 16 sizes

/-- TPOFF measures from the thread pointer and DTPOFF from the start of
the block. A GOTTPOFF field locates its slot and has no base here. -/
def tlsBase (tp start : Nat) : Option Nat → Option Nat
  | none => some tp
  | some code => if moduleOffset code then some start else none

def lowerTls (resolve : Resolve) (tp start : Nat) (p : Part) (a : Site) : Site :=
  match tlsBase tp start (p.got.lookup a.offset) with
  | some base => Tls.lower resolve base a
  | none => a

/-- Substitute the actual frame stream and lower TPOFF32/64 using the
same variant-II rounding and selected symbol types as fixed executables. -/
def lower (j : Job) (os : List Packing.OutputSection) (data : ScriptFrames.Data) : Job :=
  let header := Scripted.header os
  let tp := (header.map Mir.threadPointer).getD 0
  let start := (header.map Mir.Header.vaddr).getD 0
  let parts := j.parts.map fun p =>
    let block := if p.block.unwind then
        (data.blocks.find? (fun b => b.id == p.block.id)).getD p.block
      else { p.block with
        sites := p.block.sites.map (lowerTls (LinkResolve.lookup j.source.input) tp start p) }
    {p with block}
  {j with parts, threadPointer := some tp}

structure Extra where
  start : Nat
  fields : List LinkLayout.Field := []
  dynamic : List Program := []
  relative : Option Manifest := none

def relocate (opts : Options) (j : Job) (l : Layout) (id : Nat)
    (sizes : Sizes) (os : List Packing.OutputSection) : ResultOf Extra := do
  if opts.pie then
    let fs ← manifest j l (atId l id) opts.relax opts.pack
    let wire := Relr.emit 8 false (packedSites fs) 0
    let rows := relaBytes fs
    need (wire.length == sizes.relr && rows.length == sizes.rela && intactTables os)
      "invalid runtime PIE table layout"
    let x := piePayload j l id wire rows
    let dyn := atId l (id+3)
    let n := (dynamicBytes 0 wire.length 0 rows.length 0 0 0).length
    return ⟨x.entry,x.code ++ x.metadata,
      [dynamicView os dyn n],some fs⟩
  return {start := target l j.start}

@[inline] def Stage.alignment (s : Stage) (opts : Options) :=
  let os := Scripted.outputs s.job s.plan
  if opts.pie then (os.map fun t => t.placed.group.align).foldl max page else page

@[inline] def Stage.base (s : Stage) (opts : Options) := origin - origin % s.alignment opts

@[inline] def Stage.noteOffset (s : Stage) (x : Extra) :=
  Scripted.size s.job s.plan + 56 * x.dynamic.length

@[inline] def Stage.programs (s : Stage) (opts : Options) (x : Extra) :=
  let j := s.job
  let p := s.plan
  let os := Scripted.outputs j p
  let off := s.noteOffset x
  let body := Scripted.body j p
  let base := s.base opts
  let props := (propertyPrograms j.propertyBytes off).map fun h =>
    Program.linear {h.segment with vaddr := base+off} h.flags h.align
  [Program.linear ⟨1,0,base,body,body⟩ 4 (s.alignment opts)] ++
    (Scripted.regions j p).map Packing.Region.program ++
    (Scripted.header os).toList.map Scripted.tlsProgram ++
    (ScriptFrames.index os).toList.map ScriptFrames.program ++
    [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16] ++ props ++ x.dynamic

@[inline] def Stage.tables (s : Stage) (opts : Options) (x : Extra) : OutputTables :=
  let os := Scripted.outputs s.job s.plan
  let off := s.noteOffset x
  let original := Scripted.tablesAt s.job os off (Scripted.fileEnd s.job s.plan)
  {original with allocated := original.allocated.map fun (row : AllocSection) =>
    if row.name == LinkProperty.name then {row with addr := s.base opts + off} else row}

def directory (opts : Options) (s : Stage) (x : Extra) : ResultOf Directory := do
  let j := s.job
  let p := s.plan
  let os := Scripted.outputs j p
  let off := s.noteOffset x
  let body := Scripted.body j p
  let ph := s.programs opts x
  let t := s.tables opts x
  need (56*ph.length ≤ 65536 && off == 64+56*ph.length && off+j.propertyBytes.length ≤ body &&
    t.encodable && Scripted.endAt j p < 2^47) "runtime PIC headers or loads exceed bounds"
  need (!opts.pie || decide (Aligned j (Scripted.layout j p) ph ∧ DynamicMapped ph))
    "invalid runtime PIE alignment or dynamic mapping"
  let header := elfHeader t.osabi x.start ph.length t.shoff t.count (if opts.pie then 3 else 2)
  let cells := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let tail := if opts.pie then t.cellsWithHeaders (pieHeaders t) else t.cells
  let dir : Directory := ⟨body,t.start,t.shoff,t.count,header ++ cells ++ literalCells off j.propertyBytes,
    tail,ScriptFill.padding os (os.indexed.flatMap members)⟩
  need (dir.size ≤ Relr.Mapping.limit) "runtime PIC image too large"
  return dir

structure Image where
  image : Output
  ranges : List Unwind.Span

def Image.verified (x : Image) (b : ByteArray) :=
  x.image.verified b && Frames.check x.ranges b x.image.relative.isSome

def build (opts : Options) (src : ScriptFrames.Input) : ResultOf Image := do
  let s ← place opts src.job
  let os := Scripted.outputs s.job s.plan
  let l := Scripted.layout s.job s.plan
  need (decide (Scripted.Valid s.job s.plan)) "invalid PIC placement or non-linear TLS template"
  let frames ← ScriptFrames.render os l src.records
  let j := lower src.job os frames
  -- Reject any use of a removed frame section. A missing placement
  -- must never fall through to the default zero base.
  need (j.parts.all fun p => p.block.sites.all fun a =>
    (a.key.bind (LinkResolve.lookup j.source.input)).all fun d =>
      l.any (fun b => b.id == d.sectionId)) "missing runtime PIC relocation target"
  need (!opts.pie || decide (PieScript.Replayed src.job.options.script s.job l
      (Scripted.size s.job s.plan + 56))) "invalid runtime PIE script replay"
  let id := freshId src.job
  let x ← relocate opts j l id s.sizes os
  let dir ← directory opts s x
  let body := fields j l (atId l id) opts.relax
  return ⟨⟨⟨dir,body ++ x.fields,target l j.start⟩,x.relative⟩,frames.ranges⟩

def scripted := scriptedWith ⟨fun r => do return (← input r).job,
  fun opts j => do return (← place opts j).job,
  fun opts r => do return (← build opts (← input r)).image.plan⟩

def prepare (opts : Options) (r : Request) : ResultOf Image := do
  let src ← input r
  let x ← build opts src
  let p := x.image.plan
  if opts.relax && !p.fields.all (fun f => f.fits p.dir.size) then
    return ← build {opts with relax := false} src
  return x

def link (opts : Options) (r : Request) : ResultOf ByteArray := do
  let x ← prepare opts r
  let some b := x.image.plan.write | throw "unrepresentable runtime PIC layout or relocation"
  need (x.verified b) "invalid runtime PIC unwind or relocation table"
  return b

def check (opts : Options) (r : Request) (b : ByteArray) : Bool :=
  match prepare opts r with
  | .error _ => false
  | .ok x => x.image.plan.check b && x.verified b

def fresh (e : Pic.Repair.Edit) := link e.1 e.2

def repair : LinkDelta.Repair Unit Pic.Repair.Edit := fun s e => do
  let x ← prepare e.1 e.2
  LinkDelta.finish s (Pic.Repair.pending s.input x.image.plan) ()
    "unrepresentable runtime PIC layout or relocation" fun b =>
    need (x.verified b) "invalid runtime PIC unwind or relocation table"

end LinkReference.Pic.Combined
