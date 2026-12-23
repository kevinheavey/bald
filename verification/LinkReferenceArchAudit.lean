import LinkReferenceArchInfer
import LinkReferenceArchFrameExtent
import LinkReferencePPC64Omit
import LinkReferencePPC64Short
import LinkReferencePropertyAudit
import LinkReferenceRiscVAttributeAudit
import LinkReferenceRiscVReturn

/-! Audit static instruction relocations at a placement recovered from
the file. The producer's section order and its relaxation choices are
irrelevant to validation. -/
namespace LinkReference.Arch
open LinkObjects LinkPlan LinkObjects.Hints Relr.Elf Relr.Elf.Objects Relr.Mapping

namespace Infer

/-- Ignore disposable assembler anchors and mapping symbols. They still
participate in relocation and any instruction edits. -/
private def temporary (s : Objects.Symbol) :=
  s.binding == 0 && s.size == 0 &&
    (s.name.head? == some 36 || (LinkReserved.ascii ".L").isPrefixOf s.name || LoongArch.frameLabel s)

/-- A unique output section of the same name and size can locate an
anonymous contribution that has no incoming references. -/
private def named (b : ByteArray) (f : FileInfo) (p : Part) : Option Nat := do
  let names ← f.sections[sectionNames b]?
  guard (names.kind == 3 && names.start + names.size ≤ b.size)
  let [a] := f.sections.toList.filterMap fun s => do
    guard (s.size == p.size && s.flags &&& 2 != 0)
    let h := number b 40 8 + s.index*64
    guard ((← (nameAt b names (number b h 4)).toOption) == p.name)
    return number b (h+16) 8
    | none
  return a

private def seeds (p : InputPlan) (v : View) (stripped : Bool) : ResultOf Addresses := do
  let b := v.file
  let start := p.job.start
  let mut known := []
  if let some a := v.baseFor p start.sectionId start.value (number b 24 8) then
    known := [(start.sectionId,a)]
  if stripped then return known
  let f ← readInfoFor 8 2 p.arch.machine b
  for part in p.job.parts do
    for s in part.labels do
      if temporary s || !labelMatches p.job part s then continue
      let [t] := f.symbols.toList.filter (fun y => y.name == s.name && y.sect > 0 &&
        y.sect < f.sections.size) | continue
      let some a := v.baseFor p part.block.id s.value t.value | continue
      known := (part.block.id,a) :: known
      break
    if (known.lookup part.block.id).isNone && part.block.id != Got.owner p.job &&
        (p.job.parts.filter (·.name == part.name)).length == 1 then
      if let some a := named b f part then known := (part.block.id,a) :: known
  return known

/-- The synthetic static table can be read-only or writable. Only this
part is allowed to differ in permissions from the input plan. -/
private def gotFlags (j : Job) (b : ByteArray) (known : Addresses) : Job := Id.run do
  let id := Got.owner j
  let some addr := known.lookup id | return j
  let some load := (loads b).find? (fun h => resident addr h.segment) | return j
  if load.flags != 6 then return j
  return {j with parts := j.parts.map fun p => if p.block.id == id then {p with flags := 3} else p}

/-- Script estimates use the input alignment. A literal body may
have raised it from four to eight. Probe across one NOP for a branch
to a literal veneer and let script replay verify the new positions. -/
private def alignedCaller (v : View) (p : Part) (rs : List Fixup) (base : Nat) : Nat :=
  if base % 8 != 4 || p.alignment ≥ 8 || v.read base 4 != some 0xd503201f then base
  else
    let shifted := rs.any fun r => Id.run do
      if r.owner != p.block.id || !r.relax || !AArch64.control r.code then return false
      let pc := base + 4 + r.offset
      let some w := v.read pc 4 | return false
      let via := armTarget r pc w
      if via < ↑(base+4+p.size) then return false
      return (v.veneer via.toNat).any (·.2 == 16)
    if shifted then base+4 else base

/-- Count only the contiguous bodies referenced by this caller.
Include guards in the checked fields, even without a script. A guarded
island must start at the next available offset outside the input. -/
private def withVeneers (arch : Backend) (j : Job) (rs : List Fixup) (l : Layout)
    (b : ByteArray) : Job := Id.run do
  if arch.machine != 183 || !rs.any (fun r => AArch64.control r.code) then return j
  let v := View.mk b (segments b) [] []
  let sized := j.parts.map fun p => Id.run do
    if partPermissions p != 5 then return (p,false)
    let base := alignedCaller v p rs (atId l p.block.id).address
    let bodies := rs.filterMap fun r => do
      guard (r.owner == p.block.id && AArch64.control r.code && !AArch64.fallthrough r j)
      let pc := base+r.offset
      let a := armTarget r pc (← v.read pc 4)
      guard (a != r.destination j l && (r.leadingEnd.isSome || a ≥ ↑(base+p.size)))
      let (dest,n) ← v.veneer a.toNat r.relax
      guard ((n == 16 || (r.relax && n == 4)) && (dest : Int) == r.destination j l)
      return (a.toNat-base,r.relax,n == 4,r.leadingEnd)
    let (front,back) := bodies.eraseDups.partition fun (_,_,_,stop) => stop.isSome
    let mut part := p
    let mut cursor := none
    let mut raised := false
    for (off,_,jump,stop) in front.mergeSort (fun x y => x.1 ≥ y.1) do
      -- A copied test and its return branch can lie between two bodies.
      let pos := min (stop.getD 0) (cursor.getD (stop.getD 0))
      let a := AArch64.island (AArch64.leadingStart pos jump) true jump
      if off != a.offset || a.first < 4 || a.stop != pos then break
      part := {part with block.sites := part.block.sites ++ a.guards p.block.id}
      cursor := some a.first
      raised := true
    for (off,guarded,jump,_) in back.mergeSort (fun x y => x.1 ≤ y.1) do
      let a := AArch64.island part.size guarded jump
      if off != a.offset then break
      -- A different placement can put the continuation in this
      -- space. Only count a guard when its B is present.
      if guarded && v.read (base+a.first) 4 != some a.guardWord then break
      raised := raised || guarded
      part := {part with size := a.stop, alignment := max part.alignment (if jump then 4 else 8)
                         block.sites := part.block.sites ++ a.guards p.block.id}
    return (part,raised)
  let ids := (sized.filter Prod.snd).map (fun x => x.1.block.id)
  let placed := {j with parts := sized.map Prod.fst}
  let paths := AArch64.Returns.original j rs
  let gaps := AArch64.Returns.gaps placed (ids ++ paths.map Prod.fst)
  return AArch64.fill placed l ids gaps

/-- The offset of the second CIE distinguishes grouped and interleaved
FDEs. Build the alternative solely from the selected input records,
then process every relocation and validate all of its bytes as usual. -/
private def frameOrder (v : View) (p : InputPlan) : InputPlan := Id.run do
  let first :: _ := p.frames | return p
  if (Frame.formats p.frames).length < 2 then return p
  let id := first.pc.owner
  let some addr := v.known.lookup id | return p
  let entries := Frame.sequential 0 [] p.frames
  let some (start,f) := (Frame.headers entries).find?
    (fun (a,fmt) => a != Frame.groupStart p.frames fmt) | return p
  let some pos := mapRange v.loads v.file.size (addr+start) 20 | return p
  if Relr.Store.read (bytes v.file) pos 20 != Frame.cie p.arch.machine f then return p
  let some frame := p.job.parts.find? (·.block.id == id) | return p
  return Frame.Extent.rebuild p id p.frames frame

def measured (p : InputPlan) (v : View) : ResultOf (InputPlan × Addresses) := do
  let b := v.file
  let (shape,known) ← recover (frameOrder v p) v (p.job.parts.length+1)
  let (shape,known) := PowerOmit.reduce {v with known} shape
  let shape := PowerShort.shape {v with known} shape
  let j := gotFlags shape.job b known
  -- Count contiguous veneers even when the output following the code
  -- starts at a fixed address. Its placement alone cannot reveal growth.
  let hints := known ++ Stripped.scripted j b
  let l := (hints.map fun (id,a) => LinkPlan.Base.mk id a 0) ++ j.absoluteBases
  let sized := withVeneers p.arch j shape.rows l b
  return ({shape with job := sized},known)

/-- A script can locate frame records, generated data and functions with
no incoming references. Keep independently discovered addresses. Recompute
the rest after observing any newly visible calls or mixed CIEs. -/
def missing (v : View) (j : Job) : Addresses :=
  (Stripped.scripted j v.file).filter fun x => (v.known.lookup x.1).isNone

def replay (p : InputPlan) (v : View) (shape : InputPlan) (prior : Addresses) :
    Nat → ResultOf (InputPlan × Addresses)
  | 0 => throw "unstable script addresses in instruction audit"
  | fuel+1 => do
    let more := missing v shape.job
    if more == prior then return (shape,v.known ++ more)
    let (next,_) ← measured p {v with known := v.known ++ more}
    replay p v next more fuel

/-- Recover the instruction sizes before checking script assignments.
The assignments and generated bytes themselves are never observations. -/
def discover (p : InputPlan) (b : ByteArray) (stripped : Bool) : ResultOf (InputPlan × Addresses) := do
  need (Stripped.bounded b) "program table outside file"
  let p ← if !stripped then
    Frame.Extent.adjust p b else pure p
  let initial := View.mk b (segments b) [] (choices p)
  let v := {initial with known := ← seeds p initial stripped}
  let (shape,known) ← measured p v
  let (observed,known) ← replay p {v with known} shape [] (p.job.parts.length+2)
  let paths := p.arch.continuations
  if paths.isEmpty then return (observed,known)
  -- Anchor both endpoints. The symbol and stripped-load checks must
  -- verify the very same addresses used for the padding instruction.
  let mut bases := known
  for path in paths do
    let some start := bases.lookup path.1 | throw "missing RV64 continuation source"
    if (bases.lookup path.2).isSome then continue
    let some (a,b) := (Flow.neighbours observed.job).find? (fun (a,b) =>
      a.part.block.id == path.1 && b.part.block.id == path.2) | throw "lost RV64 continuation"
    let next := Packing.roundTo (Flow.alignment a b) (start + a.part.size)
    bases := (path.2,next) :: bases
  let l := bases.map fun (id,a) => LinkPlan.Base.mk id a 0
  let job ← RiscV.Returns.complete p.arch.ialign paths observed.job l
  return ({observed with job},bases)

def locate (p : InputPlan) (b : ByteArray) (stripped : Bool) : ResultOf (Job × List Fixup × Layout) := do
  let (shape,known) ← discover p b stripped
  let j := shape.job
  if stripped then
    let some bases := j.parts.mapM (Stripped.base (segments b) known)
      | throw "cannot recover all contributions from entry point"
    let l := bases ++ j.absoluteBases
    return (j,shape.rows,l)
  let locate := fun (out : FileInfo) (_ : List Segment) => pure fun (part : Part) => do
    let visible := {part with labels := part.labels.filter (!temporary ·)}
    let out := if p.arch.machine == 21 then powerSymbols out else out
    let some a ← labelBase j visible out (known.lookup part.block.id)
      | throw "no unambiguous contribution address"
    return a
  let l ← placeParts j b locate [] p.arch.machine
  return (j,shape.rows,l)

end Infer

namespace Audit

/-- Only a reservation measured from the end of the original input
adds a word site for the guard. The audit validates that site as well. -/
private def guarded (caller : Part) (off : Nat) (jump : Bool) : Bool :=
  [4,8].any fun distance =>
    let a := AArch64.island (off-distance) true jump
    a.offset == off && a.stop ≤ caller.size &&
      (a.guards caller.block.id).all fun s => decide (s ∈ caller.block.sites)

/-- A range extension must be in an executable file-backed load. Validate
the incoming branch, guard if present and the complete transfer path. -/
def arm (p : InputPlan) (l : Layout) (b : ByteArray) (r : Fixup) : ResultOf (List Site) := do
  let j := p.job
  -- AAELF64 permits fallthrough at an unresolved weak call. Some
  -- linkers use a NOP, which leaves LR intact, instead of BL .+4.
  if AArch64.fallthrough r j && r.original / 2^26 == AArch64.opcode r &&
      r.place j l % 4 == 0 && number b ((atId l r.owner).file+r.offset) 4 == 0xd503201f then
    return [word r.owner r.offset 0xd503201f]
  if (!r.relax && AArch64.conditional r.code) || !AArch64.control r.code ||
      AArch64.fallthrough r j then
    let compact := fun (hi : Fixup) => p.arch.mayRelax &&
      number b ((atId l hi.owner).file+hi.offset) 4 == 0xd503201f
    return ← AArch64.Relax.encodeAt j p.rows l [] compact r
  let pc := r.place j l
  let v := Infer.View.mk b (segments b) [] []
  let some w := v.read pc 4 | throw "unmapped branch"
  -- Growth in an earlier contribution can bring an already extended
  -- branch back into direct range. Follow the path actually in the file.
  let target := Infer.armTarget r pc w
  if target == r.destination j l then return ← AArch64.encode j [] r l
  need (target ≥ 0) "negative AArch64 veneer address"
  let via := target.toNat
  let some (dest,n) := v.veneer via true | throw "AArch64 branch reaches neither its target nor a veneer"
  let some caller := j.parts.find? (·.block.id == r.owner) | throw "missing caller"
  need (partPermissions caller == 5 && dest % 4 == 0 && (dest : Int) == r.destination j l &&
    (loads b).any fun h => h.flags == 5 && h.segment.kind == 1 && h.segment.vaddr ≤ via &&
      via+n ≤ h.segment.vaddr+h.segment.filesz) "invalid AArch64 veneer"
  if r.relax && (p.arch.extend r.code ||
      !(AArch64.Returns.continues j l caller || AArch64.Returns.terminal p.rows caller ||
        AArch64.Returns.detached j caller)) then
    let base := (atId l r.owner).address
    if let some stop := r.leadingEnd then
      need (base+4 ≤ via && via+n ≤ base+stop) "misplaced leading island"
    need ((n == 4 || n == 16) && base ≤ via && guarded caller (via-base) (n == 4))
      "missing AArch64 island guard"
  else if n == 4 then
    need (j.parts.all fun p =>
      let a := (atId l p.block.id).address
      via+4 ≤ a || a+p.size ≤ via) "branch island overlaps an input contribution"
  need (n == 4 || AArch64.permitsIP0 j r) "cannot clobber IP0 for local branch"
  AArch64.encode j [] {r with operand := none, addend := via} l

/-- ALIGN reserves complete NOPs. A producer may put a compressed NOP
at either end of the range or between two ordinary NOPs. -/
def nops (p : InputPlan) (l : Layout) (b : ByteArray) (r : Fixup) : ResultOf (List Site) := do
  let pc := r.place p.job l
  need ((pc+r.width) % RiscV.boundary r.addend.toNat == 0) "misplaced ALIGN padding"
  let file := (atId l r.owner).file + r.offset
  let mut i := 0
  let mut writes := []
  for _ in [:r.width/2] do
    if i == r.width then break
    if r.flags % 2 == 1 && number b (file+i) 2 == 1 then
      writes := half r.owner (r.offset+i) 1 ++ writes
      i := i+2
    else
      need (i+4 ≤ r.width && number b (file+i) 4 == 0x13) "invalid relocated ALIGN padding"
      writes := word r.owner (r.offset+i) 0x13 :: writes
      i := i+4
  need (i == r.width) "truncated relocated ALIGN padding"
  return writes

/-- GNU mode can use address zero instead of P for an absent
weak RV64 PLT entry. Accept only its exact signed displacement,
leaving ordinary 32_PCREL words and resolved PLT targets unchanged. -/
def pltRow (j : Job) (l : Layout) (r : Fixup) (raw : Nat) : Fixup :=
  let delta := r.addend - r.place j l
  if r.code == 59 && RiscV.unresolvedWeak j r &&
      decide (-2147483648 ≤ delta ∧ delta < 2147483648) &&
      raw == (delta % 4294967296).toNat
  then r.withBase 0 else r

/-- GNU ld can use JALR through x0 for an absent weak function.
Validate the original AUIPC/JALR first, then reconstruct both complete
words. A direct jump to S+A must also pass the ordinary field checks. -/
private def riscv (p : InputPlan) (l : Layout) (b : ByteArray) (r : Fixup) :
    ResultOf (List Site) := do
  let encodeAt := fun row => RiscV.encode p.arch.ialign p.job p.rows row l
  if r.code == 59 then
    let raw := number b ((atId l r.owner).file+r.offset) 4
    return ← encodeAt (pltRow p.job l r raw)
  if RiscV.unresolvedWeak p.job r && [16,17,18,19,44,45].contains r.code then
    if r.width == 8 then
      let lo := number b ((atId l r.owner).file+r.offset+4) 4
      if lo / 32768 % 32 == 0 then
        let _ ← encodeAt r
        need (RiscV.near r.addend) "weak JALR addend out of range"
        return [word r.owner r.offset (r.original % 4096),
          word r.owner (r.offset+4) (r.original / 2^32 % 32768 + (r.addend % 4096).toNat * 2^20)]
    else
      let v := Infer.View.mk b (segments b) [] []
      if Infer.rv v p.job p.rows r (r.place p.job l) == some r.addend then
        return ← encodeAt (r.withBase 0)
  encodeAt r

def encode (p : InputPlan) (l : Layout) (b : ByteArray) (r : Fixup) : ResultOf (List Site) :=
  if p.arch.machine == 183 then arm p l b r
  else if p.arch.machine == 21 then PPC64.encode p.job r l
  else if p.arch.machine == 258 then LoongArch.encode p.job r l
  else if r.code == 43 then nops p l b r
  else riscv p l b r

def Accepts (arch : Backend) (j : Job) (l : Layout) (b : ByteArray) :=
  Supported j ∧ Mapping j l b arch.machine ∧
  number b 48 4 = arch.flags ∧ number b 24 8 % arch.ialign = 0 ∧ ValidAt j.source l b

def check (p : InputPlan) (l : Layout) (b : ByteArray) : ResultOf Job := do
  let j ← materialize p.job p.rows (encode p l b)
  if decide (Supported j) && decide (Mapping j l b p.arch.machine) &&
      number b 48 4 == p.arch.flags && number b 24 8 % p.arch.ialign == 0 &&
      validateAt j.source l b then return j
  throw "observed bytes or load map do not implement target relocations"

end Audit

def auditAttributes (p : InputPlan) (b : ByteArray) (stripped : Bool) : ResultOf Unit :=
  if !stripped && p.arch.machine == 243 then RiscV.Attributes.audit p.arch.attributes b else pure ()

def audit (p : InputPlan) (b : ByteArray) (stripped : Bool) : ResultOf (Job × Layout) := do
  let (j,rs,l) ← Infer.locate p b stripped
  auditAttributes p b stripped
  -- The kernel enforces branch targets if the note asks for them. The
  -- note must therefore be the intersection of the selected inputs.
  PropertyAudit.verify p.job b stripped (machine := p.arch.machine)
  return (← Audit.check {p with job := j, rows := rs} l b,l)

end LinkReference.Arch
