import LinkReferenceArchFrames

/-! Decode selected input files and lower their instruction encodings
to the common checked ELF writer. -/
namespace LinkReference.Arch
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

private def readFixups (arch : Backend) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (sec : Section) : ResultOf (List Fixup × List Ref) := do
  let tables := tablesFor f sec
  need (tables.all fun t => t.kind == 4 && t.stride == 24 && t.size % 24 == 0 &&
    t.link == f.table && (sec.kind != 8 || t.size == 0)) "expected RELA on file data"
  let mut rows : List Fixup := []
  let mut markers := []
  for t in tables do
    let mut hint := false
    for n in [0:t.size/24] do
      let p := t.start + n*24
      if hint then
        hint := false
        continue
      let off := number b p 8
      let code := number b (p+8) 4
      if arch.marker code then
        need (off ≤ sec.size) "out-of-section marker"
        if number b (p+12) 4 != 0 then markers := (← readMarker idx b f p) :: markers
        continue
      let a := LinkLayout.signed64 (number b (p+16) 8)
      let width ← arch.span code a b (sec.start+off) (sec.size-off)
      need (off + width ≤ sec.size) "out-of-section relocation"
      let ref ← if number b (p+12) 4 == 0 then pure none
        else some <$> readMarker idx b f p
      -- A late instruction patch may follow another row at its exact
      -- offset, even with intervening rows. Partial overlaps and an
      -- ordinary relocation after a patch still fail the checks below.
      if arch.patch code then
        if let some prev := rows.find? (·.offset == off) then
          need (prev.width == width) "instruction patch width mismatch"
          rows := rows.map fun r => if r.offset == off then
            {r with more := r.more ++ [⟨code,ref,a⟩]} else r
          continue
      if let prev :: rest := rows then
        if n > 0 && prev.offset == off && prev.width == width &&
            arch.compose (number b (p-16) 4) code then
          rows := {prev with more := prev.more ++ [⟨code,ref,a⟩]} :: rest
          continue
      need (rows.all fun r => decide (off + width ≤ r.offset ∨ r.offset + r.width ≤ off))
        "overlapping input relocations"
      -- A relaxation hint belongs only to the immediately preceding
      -- relocation in the same table. Never consume a symbol-bearing row.
      if n+1 < t.size/24 && arch.relaxHint code (number b (p+32) 4) then
        need (number b (p+24) 8 == off && number b (p+36) 4 == 0 && number b (p+40) 8 == 0)
          "invalid relaxation hint"
        hint := true
      let orig := arch.original code b (sec.start+off) width
      rows := ⟨sec.index + LinkIndex.stride * idx,off,code,ref,a,orig,width,
        hint || arch.extend code,number b 48 4,[],none,none⟩ :: rows
  return (rows.reverse,markers.reverse)

def readObject (arch : Backend) (rs : Packing.ScriptLayout.Rules) (idx : Nat) (b : ByteArray) :
    ResultOf (UnitFile × List Fixup × List Frame.Record) := do
  let f ← readInfoFor 8 1 arch.machine b
  need (arch.acceptsFlags (number b 48 4)) "unsupported ELF flags"
  inspectSections b f rs
  let md ← metadata idx b .reference (← arch.declarations f)
  let mut parts := []
  let mut fixups := []
  let mut frames := []
  for sec in f.sections do
    if sec.flags &&& 2 == 0 then continue
    if sec.kind == 7 then
      if let some (part,_) ← readPart idx b .reference f md sec then parts := part :: parts
      continue
    let (rs,markers) ← readFixups arch idx b f sec
    if sec.size == 0 then continue
    let header := number b 40 8 + sec.index*64
    let name ← nameAt b md.strings (number b header 4)
    need (flagsOk .reference b f sec && (sec.kind == 1 || sec.kind == 8))
      "unsupported allocated section"
    if isUnwind name then
      frames := (← Frame.read arch.machine md.object b f sec rs markers) :: frames
      continue
    let id := sec.index + LinkIndex.stride * idx
    let literals := if sec.kind == 8 then [] else
      ((List.range sec.size).filter fun i =>
        !rs.any (fun r => decide (r.offset ≤ i ∧ i < r.offset + r.width))).map (literal b sec id)
    let block : Block := ⟨md.object,id,literals,retainedFlag sec,false,markers ++ (rs.flatMap Fixup.terms).filterMap Term.operand,none⟩
    let labels := f.symbols.toList.filter fun sym => sym.sect == sec.index && !sym.name.isEmpty
    parts := Part.mk block sec.size sec.flags (sec.kind == 8) name (number b (header+48) 8) labels sec.stride [] false :: parts
    fixups := (rs.map fun r => {r with flags := arch.siteFlags labels r.offset r.flags}) :: fixups
  return (⟨md.object,parts.reverse,constants idx f⟩,fixups.reverse.flatten,frames.reverse.flatten)

/-- After selection, keep the markers and replace the payload of each
live block. Section sizes must already account for any change of layout. -/
def install (j : Job) (writes : List Site) : ResultOf Job := do
  let parts := j.parts.map fun p =>
    let fields := writes.filter fun s => s.owner == p.block.id
    {p with block.sites := p.block.sites ++ fields}
  let out := {j with parts, source.blocks := parts.map Part.block}
  let live := sites out.source (oracle out.source.input)
  need (decide (layout out = layout j)) "relocation changed placement"
  need (writes.all fun s => decide (s ∈ live)) "lost relocation after placement"
  return out

/-- Several control transfers can request the same stub. Coalesce
only identical writes in such a plan. The writer still checks all
other overlaps, and input relocations must be disjoint at decoding. -/
def materialize (j : Job) (rs : List Fixup)
    (emit : Fixup → ResultOf (List Site)) (share : Bool := false) : ResultOf Job := do
  let writes := (← rs.mapM emit).flatten
  install j (if share then writes.eraseDups else writes)

/-- Keep the selected operands in input coordinates until the producer
or the audit chooses the placement and instruction widths. -/
structure InputPlan where
  arch : Backend
  job : Job
  rows : List Fixup
  frames : List Frame.Record

def prepare (arch : Backend) (objects : List ByteArray) (gc : Bool) (opt : LinkOptions)
    (trial : Bool := false) :
    ResultOf InputPlan := do
  let opt := {opt with riscvAttributes := arch.attributes}
  let rules := Packing.ScriptLayout.rules opt
  let inputs ← objects.indexed.mapM fun (idx,b) => readObject arch rules idx b
  let (i,parts,abs) ← assemble inputs.length opt .reference (inputs.map Prod.fst)
  let all := inputs.flatMap (·.2.1)
  let j ← arch.initial all gc opt i parts abs
  let rows := all.filter fun r => j.parts.any (·.block.id == r.owner)
  let (j,live,frames) ← Frame.reserve arch.machine j (inputs.flatMap (·.2.2)) rows
  let live ← arch.selectRows j live trial
  let uses ← (live.filter fun r => arch.got r.code).mapM fun r => do
    need (r.addend == 0 || arch.gotAddend r.code) "unexpected GOT addend"
    r.gotKey
  let placed ← Got.reserve j uses (live.any fun r => arch.gotBase r.code)
  return ⟨arch,placed,live,frames⟩

def InputPlan.finish (plan : InputPlan) : ResultOf Job := do
  let ⟨arch,placed,live,_⟩ := plan
  let final ← arch.relocate placed live
  need (decide (final.options.riscvAttributes = arch.attributes)) "relocation changed attributes"
  need (target (layout final) final.start % arch.ialign == 0) "unaligned entry point"
  if Supported final then return final
  throw "invalid executable entry or load limit"

def image (arch : Backend) (j : Job) : Runtime.Image :=
  ⟨j.source,layout j,directory j arch.machine arch.flags,[]⟩

def InputPlan.image (plan : InputPlan) : ResultOf Runtime.Image := do
  return Arch.image plan.arch (← plan.finish)

/-- The same executable operation is used at the IO boundary and in
the loader proofs. No assumptions about a reference file are required. -/
def InputPlan.link (p : InputPlan) : ResultOf ByteArray := do
  let j ← p.finish
  let some b := (Arch.image p.arch j).encode | throw "unrepresentable layout or relocation"
  return b

end LinkReference.Arch
