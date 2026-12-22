import LinkReferenceScriptRuntime

/-! Static runtime images use the ordinary archive, binding, GC and
field contracts, with a packed TLS template before the ordinary loads. -/
namespace LinkReference.Runtime
open LinkObjects LinkPlan LinkResolve Relr.Elf
open Relr.Dynamic.TlsLayout.Mir (Header threadPointer)

def Image.encode (x : Image) : Option ByteArray := do
  let d := x.dir
  guard (d.Protected (plan x.source x.placement (lookup x.source.input)))
  let base ← Cell.pack d.size d.cells
  emit x.source x.placement base

def Image.check (x : Image) (b : ByteArray) :=
  decide (x.dir.Present b) && validateAt x.source x.placement b

theorem Image.correct {x : Image} {b : ByteArray} (ok : x.encode = some b) :
    x.dir.Present b ∧ ValidAt x.source x.placement b := by
  by_cases safe : x.dir.Protected (plan x.source x.placement (oracle x.source.input)) <;>
    simp [encode,lookup_oracle,safe,guard,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨base,packed,wrote⟩ := ok
  exact pack_emit_correct safe packed wrote

theorem Image.roundTrip {x : Image} {b : ByteArray} (ok : x.encode = some b) :
    x.check b = true := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff] using correct ok

def moduleBase := LinkReserved.ascii "_TLS_MODULE_BASE_"

/-- Check selected declarations, including undefined rows. Looking
only at the winner would incorrectly turn an ordinary absolute field
into a TP offset if the two input symbol types disagreed. The psABI
name for the start of the block has no definition. Its accesses have
already been rewritten, and any that remain are still unresolved. -/
def checkTypes (files : List ByteArray) (i : Input) : ResultOf Unit := do
  let index := winners i
  for obj in select i do
    let some idx := obj.fileSlot | continue
    let some b := files[idx]? | throw "missing selected object"
    let f ← Objects.readInfoAs 8 1 b
    for s in f.symbols do
      if s.binding != 0 && !(s.sect == 0 && s.name == moduleBase) then
        let tls := (index.find (key s.name)).any fun d => d.kind == 6
        need (tls == (s.kind == 6)) "unresolved or inconsistent TLS symbol"

def tables (j : Job) (ts : List Tls.Slot) (os : List Packing.OutputSection)
    (xs : List Slot) (base symoff : Nat) : OutputTables :=
  let view := j.forLabels
  let index := winners view.source.input
  let tls := ts.indexed.flatMap fun (i,s) => partLabelsWith view index.find s.part i s.base.address
  let syms := tls.map (Tls.publish base) ++ sectionLabels j xs ++
    absolutes j ++ j.options.definitions.map (assignedLabel j)
  let locals := syms.filter fun s => s.info < 16
  let globals := uniqueGlobals (syms.filter fun s => s.info ≥ 16)
  let owned := fun (s : Packing.OutputSection) =>
    let row := Packing.linkedRow os ts.length s
    let first := s.placed.group.first.block.linkOrder.bind fun id => ts.findIdx? (·.part.block.id == id)
    {row with link := (first.map (· + 1)).getD row.link}
  ⟨ts.map Tls.Slot.row ++ os.map owned,
    ⟨[],0,0,0,0,0⟩ :: (locals ++ globals),locals.length+1,symoff,[]⟩

def place (j : Job) (files : List ByteArray) : ResultOf Image := do
  let (frames,parts) := j.parts.partition (·.block.unwind)
  let (tls,ordinary) := parts.partition (fun p => isTls p.flags)
  let sections := Packing.ordinary ordinary
  need (Packing.validOrder ((Tls.arranged tls).map (·.block.id)) sections) "SHF_LINK_ORDER records cannot follow their owners"
  let groups := Packing.runs sections
  let reserved := (if tls.isEmpty then 2 else 4) + (if frames.isEmpty then 0 else 2)
  let off := 64 + 56*(groups.length + reserved + j.propertyCount + (sections.filter (·.first.note)).length)
  let body := up (off + j.propertyBytes.length)
  let ts := Tls.template body tls
  let h := Tls.header ts
  let pos := (h.map fun t => up (t.vaddr+t.memsz)).getD (origin+body)
  let file := (h.map fun t => max body (up (t.offset+t.filesz))).getD body
  let normal := Packing.allocate pos file groups
  let os := normal.flatMap Packing.Region.outputs
  let xs := (os.indexedFrom ts.length).flatMap members
  let l := ts.map Tls.Slot.base ++ xs.map Slot.base ++ j.absoluteBases
  let tp := (h.map threadPointer).getD 0
  let srcParts := parts.map (Tls.lowerBlock (lookup j.source.input) tp ∘ Part.block)
  let src := { j.source with blocks := srcParts, gc := false }
  -- The original graph has already selected the live code. Only those
  -- placements can supply a PC when compacting the frame records.
  let inputs := (← frames.mapM (Frames.read files)).flatten
  let live := inputs.filterMap (Frames.retain l)
  let limit := Packing.extent true pos file groups
  let endPos := Packing.extent false pos file groups
  let extra ← Frames.write endPos limit live
  let rows := tables j ts os xs ((h.map Header.vaddr).getD 0) (limit + (extra.size+7)/8*8)
  let t := { rows with allocated := rows.allocated ++ extra.sections ++ propertySections j.propertyBytes off }
  let count := t.count
  let ph : List Program := [Program.linear ⟨1,0,origin,body,body⟩ 4 page] ++
    h.toList.flatMap Tls.programs ++ normal.map (fun s => s.program) ++
    extra.programs ++ [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16] ++ propertyPrograms j.propertyBytes off ++ notePrograms os
  let hdr := elfHeader t.osabi (target l j.start) ph.length t.shoff count
  let cells := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let dir : Directory := ⟨body,limit,t.shoff,count,hdr ++ cells ++ literalCells off j.propertyBytes,extra.cells ++ t.cells,
    Startup.padding xs⟩
  need (endPos + extra.size < 2^47 && 56*ph.length ≤ 65536 && count < 2^32 &&
    dir.size ≤ Relr.Mapping.limit) "runtime image too large"
  return ⟨src,l,dir,live.map Frames.Live.span⟩

/-- Keep existing audit placements when every FDE can still be copied.
Only switch automatically when GC leaves a dangling PC in a live section. -/
def needsCompaction (r : Request) : Bool := Id.run do
  if !r.gc then return false
  let .ok ms := r.members | return false
  let .ok j := parseWith r.regular ms true r.options .runtime | return false
  let ids := j.parts.map (·.block.id)
  return j.parts.any fun p => p.block.unwind && p.block.sites.any fun a =>
    (a.key.bind (lookup j.source.input)).any fun d => !ids.contains d.sectionId

def input (r : Request) : ResultOf (Job × List ByteArray) := do
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let ms ← archiveGroup r.regular.length r.archives .runtime
  let files := r.regular ++ ms
  let rules := Packing.ScriptLayout.rules r.options
  Sequence.inspectAll rules r.regular
  let j ← parseWith r.regular ms r.gc r.options .runtime
  Sequence.inspectAll rules (selectedMembers r.regular.length ms j.source.input)
  checkTypes files j.source.input
  need (j.parts.any fun p => p.block.id == j.start.sectionId && partPermissions p == 5 &&
    j.start.value < p.size) "invalid executable entry"
  return (j,files)

def observe (r : Request) : ResultOf Job := do
  let (j,files) ← input r
  return (← ScriptFrames.reserve j files).job

def prepare (r : Request) : ResultOf Image := do
  let (j,files) ← input r
  if let some src := r.options.script then
    let data ← ScriptFrames.reserve j files
    return ← Scripted.place data.job src data.records
  place j files

def link (r : Request) : ResultOf ByteArray := do
  let x ← prepare r
  let some b := x.encode | throw "unrepresentable runtime layout or relocation"
  need (Frames.check x.ranges b) "unwind table failed verification"
  return b

def check (r : Request) (b : ByteArray) : Bool :=
  match prepare r with
  | .error _ => false
  | .ok x => x.check b && Frames.check x.ranges b

theorem link_correct {r : Request} {b : ByteArray} (ok : link r = .ok b) :
    check r b = true := by
  obtain ⟨x,ready,rest⟩ := bind_read ok
  split at rest
  · rename_i out encoded
    obtain ⟨_,valid,same⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at same
    subst out
    simp only [check,ready,Image.roundTrip encoded,checked valid,Bool.and_self]
  · contradiction

end LinkReference.Runtime
