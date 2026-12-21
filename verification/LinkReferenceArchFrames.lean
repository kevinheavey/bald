import LinkReferenceArchTypes

/-! Static AArch64 and RISC-V zR frame contributions. Keep the initial
PC separate from RISC-V differences in the range and CFA program. Drop
records for discarded code before constructing a single frame section. -/
namespace LinkReference.Arch.Frame
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- DW_EH_PE_pcrel | DW_EH_PE_sdata4, one-byte code alignment.
The data alignment, return-address register and SP differ by machine. -/
def cie (machine : Nat) : List Nat :=
  [16,0,0,0,0,0,0,0,1,0x7a,0x52,0,1] ++
    if machine == 183 then [0x7c,30,1,0x1b,12,31,0] else [0x78,1,1,0x1b,12,2,0]

structure Record where
  pc : Fixup
  code : Nat
  first : Nat
  stop : Nat
  payload : List Nat
  updates : List Fixup

def Record.size (r : Record) := 12 + r.payload.length

private def point (obj : Object) (f : FileInfo) (t : Term) : ResultOf (Nat × Nat) := do
  let some ref := t.operand | throw "missing local frame operand"
  let some d := obj.defs.find? (·.key == ref.key) | throw "missing frame definition"
  let some code := f.sections[d.sectionId%65536]? | throw "missing frame target"
  let pos := (↑d.value : Int) + t.addend
  need (!external ref.key && (d.kind == 3 || t.addend == 0) &&
    code.kind == 1 && code.flags &&& 7 == 6 && decide (0 ≤ pos ∧ pos ≤ ↑code.size))
    "invalid frame code reference"
  return (d.sectionId,pos.toNat)

private def difference (obj : Object) (f : FileInfo) (id : Nat) (r : Fixup) :
    ResultOf (Nat × Nat) := do
  let [hi,lo] := r.terms | throw "expected a frame label difference"
  let (a,stop) ← point obj f hi
  let (b,start) ← point obj f lo
  need (a == id && b == id && start ≤ stop) "cross-section or negative frame range"
  return (start,stop)

/-- A variable range uses ADD32/SUB32. CFA advance operations can
also contain SET6/SUB6 or a wider SET/SUB pair. Only the operand bytes
belong to the relocation. The CFA program itself is copied. -/
private def validate (obj : Object) (f : FileInfo) (id start : Nat) (b : ByteArray)
    (pos : Nat) (xs : List Fixup) : ResultOf Nat := do
  let raw := number b (pos+12) 4
  let stop ← match xs.find? (·.offset == 12) with
    | none => pure (start+raw)
    | some r => do
      need (r.code == 35 && r.more.map Term.code == [39] && raw == 0) "invalid FDE length"
      let (i,k) ← difference obj f id r
      need (i == start) "inconsistent frame start"
      pure k
  let some code := f.sections[id%65536]? | throw "missing frame target"
  need (start < stop && stop ≤ code.size && stop-start < 2^31) "frame outside function section"
  for r in xs do
    if r.offset == 12 then continue
    need (r.offset ≥ 17) "relocation in frame header"
    if r.code == 53 then
      need (r.more.map Term.code == [52] && r.original / 64 == 1) "invalid advance_loc"
    else
      let n := Nat.log2 r.width
      need (r.code == 54+n && r.more.map Term.code == [37+n] && n ≤ 2 &&
        r.offset ≥ 18 && number b (pos+r.offset-1) 1 == n+2) "invalid frame advance"
    let (i,k) ← difference obj f id r
    let limit := if r.code == 53 then 64 else 256^r.width
    need (start ≤ i && k ≤ stop && k-i < limit) "frame advance outside record"
  return stop

def read (machine : Nat) (obj : Object) (b : ByteArray) (f : FileInfo)
    (s : Section) (rs : List Fixup) : ResultOf (List Record) := do
  need (s.kind == 1 && s.flags == 2 && s.size ≥ 20 &&
    Relr.Store.read (bytes b) s.start 20 == cie machine) "unsupported frame CIE"
  need (f.symbols.all fun x => x.sect != s.index ||
    (x.binding == 0 && x.value == 0 && x.size == 0 &&
      (x.name.isEmpty || (LinkReserved.ascii "$d").isPrefixOf x.name)))
    "named frame contribution"
  need ((markerPositions b f s).isEmpty && rs.all (·.offset ≥ 20)) "relocation in CIE or frame marker"
  let mut off := 20
  let mut records := []
  for _ in [:s.size/4] do
    if off == s.size then break
    let pos := s.start+off
    let next := Cfi.stop b s off
    need (off+17 ≤ next && next ≤ s.size && next%4 == 0 &&
      number b (pos+4) 4 == off+4 && number b (pos+8) 4 == 0 &&
      number b (pos+16) 1 == 0) "invalid FDE header"
    let rows := rs.filter fun r => off ≤ r.offset && r.offset < next
    let some pc := rows.find? (·.offset == off+8) | throw "missing FDE initial PC"
    need (pc.code == (if machine == 183 then 261 else 57) && pc.more.isEmpty &&
      rows.all (fun r => r.offset + r.width ≤ next && (r.offset == off+8 || off+12 ≤ r.offset)))
      "invalid FDE relocation"
    let (id,start) ← point obj f ⟨pc.code,pc.operand,pc.addend⟩
    let updates := (rows.filter (·.offset != off+8)).map fun r => {r with offset := r.offset-off}
    let stop ← validate obj f id start b pos updates
    let payload := Relr.Store.read (bytes b) (pos+12) (next-(off+12))
    records := ⟨pc,id,start,stop,payload,updates⟩ :: records
    off := next
  need (off == s.size && !records.isEmpty) "incomplete frame section"
  return records.reverse

def live (j : Job) (r : Record) := j.parts.any (·.block.id == r.code)

def positions (off : Nat) : List Record → List (Nat × Record)
  | [] => []
  | r :: rs => (off,r) :: positions (off+r.size) rs

def pcField (id off : Nat) (r : Record) : Site :=
  {r.pc.field .pc32 with owner := id, offset := off+8}

def fields (id off : Nat) (r : Record) : List Site :=
  let data := r.payload.indexed.filterMap fun (i,x) =>
    if r.updates.any (fun u => u.offset ≤ i+12 && i+12 < u.offset+u.width)
    then none else some (Site.mk id (off+12+i) .literal none x false)
  word id off (r.size-4) :: word id (off+4) (off+4) :: pcField id off r :: data

def part (machine id : Nat) (obj : Object) (records : List Record) : Part :=
  let header := (cie machine).indexed.map fun (i,x) => Site.mk id i .literal none x false
  let body := (positions 20 records).flatMap fun (off,r) => fields id off r
  let stop := 20 + (records.map Record.size).sum
  let block : Block := ⟨obj,id,header ++ body ++ [word id stop 0],false,true,[]⟩
  ⟨block,stop+4,2,false,LinkReserved.ascii ".eh_frame",8,[],0⟩

def adjustments (id : Nat) (rs : List Record) :=
  (positions 20 rs).flatMap fun (off,r) =>
    r.updates.map fun u => {u with owner := id, offset := off+u.offset}

/-- A fixed FDE range cannot track deletions inside the function.
Keep optional edits there wide and refuse a mandatory ALIGN change.
Relocatable ranges and CFA advances follow the edited labels. -/
def fixed (r : Record) (x : Fixup) :=
  r.code == x.owner && x.offset < r.stop && r.first < x.offset+x.width &&
    !r.updates.any (·.offset == 12)

def reserve (machine : Nat) (j : Job) (frames : List Record) (rs : List Fixup) :
    ResultOf (Job × List Fixup) := do
  let kept := frames.filter (live j)
  let first :: _ := kept | return (j,rs)
  let some p := j.parts.find? (·.block.id == first.code) | throw "missing frame code"
  let id := first.pc.owner
  let frame := part machine id p.block.object kept
  need (frame.size < 2^31 && j.parts.all fun q => q.block.id != id)
    "frame contribution too large or conflicting"
  let placed ← selectParts j.source.gc j.options .reference j.source.input (j.parts ++ [frame]) j.absolute
  need (placed.parts.any (·.block.id == id) && kept.all (live placed)) "lost live frame record"
  let code ← rs.mapM fun r => do
    if machine != 243 || !kept.any (fun f => fixed f r) then return r
    need (r.code != 43) "ALIGN inside fixed frame range"
    return {r with relax := false}
  return (placed,code ++ adjustments id kept)

end LinkReference.Arch.Frame
