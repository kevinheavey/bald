import LinkReferenceArchTypes

/-! Static ELF64 zR frame contributions. Keep the initial
PC separate from label differences in the range and CFA program. Drop
records for discarded code before constructing a single frame section. -/
namespace LinkReference.Arch.Frame
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

inductive Format where
  | llvm | gnu | gnuRegister
  deriving DecidableEq

/-- DW_EH_PE_pcrel | DW_EH_PE_sdata4. GNU and LLVM use different
code/data alignment factors, and GNU RV64 uses CIE version 3. Binutils
2.42 on RV64 uses DW_CFA_def_cfa_register followed by DW_CFA_nop.
LoongArch always does, but 2.42 has data alignment -4 instead of -8.
Keep these CIEs distinct so the writer and audit preserve their bytes. -/
def cie (machine : Nat) (format : Format) : List Nat :=
  [16,0,0,0,0,0,0,0] ++ match machine,format with
    | 183,.llvm => [1,0x7a,0x52,0,1,0x7c,30,1,0x1b,12,31,0]
    | 183,.gnu  => [1,0x7a,0x52,0,4,0x78,30,1,0x1b,12,31,0]
    | 21,.llvm  => [1,0x7a,0x52,0,4,0x78,65,1,0x1b,12,1,0]
    | 258,.llvm => [1,0x7a,0x52,0,1,0x78,1,1,0x1b,12,3,0]
    | 258,.gnu  => [1,0x7a,0x52,0,1,0x78,1,1,0x1b,13,3,0]
    | 258,.gnuRegister => [1,0x7a,0x52,0,1,0x7c,1,1,0x1b,13,3,0]
    | 243,.llvm => [1,0x7a,0x52,0,1,0x78,1,1,0x1b,12,2,0]
    | 243,.gnu  => [3,0x7a,0x52,0,1,0x7c,1,1,0x1b,12,2,0]
    | 243,.gnuRegister => [3,0x7a,0x52,0,1,0x7c,1,1,0x1b,13,2,0]
    | _,_       => []

structure Record where
  format : Format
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
  let some code := f.sections[d.sectionId%LinkIndex.stride]? | throw "missing frame target"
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
private def validate (machine : Nat) (obj : Object) (f : FileInfo) (id start : Nat) (b : ByteArray)
    (pos : Nat) (xs : List Fixup) : ResultOf Nat := do
  let loong := machine == 258
  let raw := number b (pos+12) 4
  let stop ← match xs.find? (·.offset == 12) with
    | none => pure (start+raw)
    | some r => do
      need (r.code == (if loong then 50 else 35) &&
        r.more.map Term.code == [if loong then 55 else 39] && raw == 0) "invalid FDE length"
      let (i,k) ← difference obj f id r
      need (i == start) "inconsistent frame start"
      pure k
  let some code := f.sections[id%LinkIndex.stride]? | throw "missing frame target"
  need (start < stop && stop ≤ code.size && stop-start < 2^31) "frame outside function section"
  for r in xs do
    if r.offset == 12 then continue
    need (r.offset ≥ 17) "relocation in frame header"
    let six := r.code == (if loong then 105 else 53)
    if six then
      need (r.more.map Term.code == [if loong then 106 else 52] && r.original / 64 == 1 &&
        (!loong || r.original%64 == 0)) "invalid advance_loc"
    else
      let n := Nat.log2 r.width
      let pair := if loong then r.code == 46+r.width && r.more.map Term.code == [51+r.width] &&
        r.original == 0 && r.width != 3 else r.code == 54+n && r.more.map Term.code == [37+n]
      need (pair && n ≤ 2 &&
        r.offset ≥ 18 && number b (pos+r.offset-1) 1 == n+2) "invalid frame advance"
    let (i,k) ← difference obj f id r
    let limit := if six then 64 else 256^r.width
    need (start ≤ i && k ≤ stop && k-i < limit) "frame advance outside record"
  return stop

def read (machine : Nat) (obj : Object) (b : ByteArray) (f : FileInfo)
    (s : Section) (rs : List Fixup) (markers : List Ref) : ResultOf (List Record) := do
  need (s.kind == 1 && s.flags == 2 && s.size ≥ 20) "unsupported frame contribution"
  let header := Relr.Store.read (bytes b) s.start 20
  let choices := [Format.llvm,.gnu] ++ (if machine == 243 || machine == 258 then [.gnuRegister] else [])
  let some format := choices.find? (fun fmt => header == cie machine fmt)
    | throw "unsupported frame CIE"
  need (f.symbols.all fun x => x.sect != s.index ||
    (x.binding == 0 && x.size == 0 && ((x.value == 0 && x.name.isEmpty) ||
      (x.kind == 0 && x.value < s.size && (LinkReserved.ascii "$d").isPrefixOf x.name))))
    "named frame contribution"
  need (markers.isEmpty && rs.all (·.offset ≥ 20)) "relocation in CIE or frame marker"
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
    let initial := match machine with
      | 21 => 26
      | 183 => 261
      | 258 => 99
      | _ => 57
    need (pc.code == initial && pc.more.isEmpty &&
      rows.all (fun r => r.offset + r.width ≤ next && (r.offset == off+8 || off+12 ≤ r.offset)))
      "invalid FDE relocation"
    let (id,start) ← point obj f ⟨pc.code,pc.operand,pc.addend⟩
    let updates := (rows.filter (·.offset != off+8)).map fun r => {r with offset := r.offset-off}
    let stop ← validate machine obj f id start b pos updates
    let payload := Relr.Store.read (bytes b) (pos+12) (next-(off+12))
    records := ⟨format,pc,id,start,stop,payload,updates⟩ :: records
    off := next
  need (off == s.size && !records.isEmpty) "incomplete frame section"
  return records.reverse

def live (j : Job) (r : Record) := j.parts.any (·.block.id == r.code)

def positions (off : Nat) : List Record → List (Nat × Record)
  | [] => []
  | r :: rs => (off,r) :: positions (off+r.size) rs

/-- A CIE is followed by all its live FDEs. Preserve the first-use
order of distinct CIEs and the input order inside each group. -/
def formats (rs : List Record) := (rs.map Record.format).eraseDups

def members (rs : List Record) (f : Format) := rs.filter (·.format == f)

def groupSize (rs : List Record) (f : Format) :=
  20 + ((members rs f).map Record.size).sum

def groupStart (rs : List Record) (f : Format) :=
  (((formats rs).takeWhile (· != f)).map (groupSize rs)).sum

def endOffset (rs : List Record) := ((formats rs).map (groupSize rs)).sum

def entries (rs : List Record) :=
  (formats rs).flatMap fun f =>
    let start := groupStart rs f
    (positions (start+20) (members rs f)).map fun row => (start,row)

/-- Some external linkers instead preserve input order across formats.
Emit each CIE just before its first live record. -/
def sequential (pos : Nat) (seen : List (Format × Nat)) :
    List Record → List (Nat × Nat × Record)
  | [] => []
  | r :: rs =>
    let prior := seen.lookup r.format
    let start := prior.getD pos
    let off := if prior.isSome then pos else pos+20
    (start,off,r) :: sequential (off+r.size) ((r.format,start)::seen) rs

def headers (rows : List (Nat × Nat × Record)) :=
  (rows.map fun (start,_,r) => (start,r.format)).eraseDups

def pcField (id off : Nat) (r : Record) : Site :=
  {r.pc.field .pc32 with owner := id, offset := off+8}

def fields (id start off : Nat) (r : Record) : List Site :=
  let data := r.payload.indexed.filterMap fun (i,x) =>
    if r.updates.any (fun u => u.offset ≤ i+12 && i+12 < u.offset+u.width)
    then none else some (Site.mk id (off+12+i) .literal none x false)
  word id off (r.size-4) :: word id (off+4) (off+4-start) :: pcField id off r :: data

def render (machine id : Nat) (obj : Object) (stop : Nat)
    (rows : List (Nat × Nat × Record)) : Part :=
  let header := (headers rows).flatMap fun (start,f) =>
    (cie machine f).indexed.map fun (i,x) => Site.mk id (start+i) .literal none x false
  let body := rows.flatMap fun (start,off,r) => fields id start off r
  -- Only selected code contributes records. This single, already
  -- compacted output has ordinary references to that code. Retain it
  -- during relayout so scripts can place it as a read-only input.
  let block : Block := ⟨obj,id,header ++ body ++ [word id stop 0],true,false,[],none⟩
  ⟨block,stop+4,2,false,LinkReserved.ascii ".eh_frame",8,[],0,[],false,none⟩

def part (machine id : Nat) (obj : Object) (records : List Record) : Part :=
  render machine id obj (endOffset records) (entries records)

def adjustments (id : Nat) (rows : List (Nat × Nat × Record)) :=
  rows.flatMap fun (_,off,r) =>
    r.updates.map fun u => {u with owner := id, offset := off+u.offset}

/-- A fixed FDE range cannot track deletions inside the function.
Keep optional edits there wide and refuse a mandatory ALIGN change.
Relocatable ranges and CFA advances follow the edited labels. -/
def fixed (r : Record) (x : Fixup) :=
  r.code == x.owner && x.offset < r.stop && r.first < x.offset+x.width &&
    !r.updates.any (·.offset == 12)

def reserve (machine : Nat) (j : Job) (frames : List Record) (rs : List Fixup) :
    ResultOf (Job × List Fixup × List Record) := do
  let kept := frames.filter (live j)
  let first :: _ := kept | return (j,rs,[])
  let some p := j.parts.find? (·.block.id == first.code) | throw "missing frame code"
  let id := first.pc.owner
  let frame := part machine id p.block.object kept
  need (frame.size < 2^31 && j.parts.all fun q => q.block.id != id)
    "frame contribution too large or conflicting"
  let placed ← selectParts j.source.gc j.options .reference j.source.input (j.parts ++ [frame]) j.absolute
  -- Selection can only remove inputs. Require the entire sequence,
  -- including the compacted frame, to survive this second pass.
  need (placed.parts.length == j.parts.length+1) "lost code or live frame record"
  let code ← rs.mapM fun r => do
    if (machine != 243 && machine != 258) || !kept.any (fun f => fixed f r) then return r
    need (r.code != (if machine == 243 then 43 else 102)) "ALIGN inside fixed frame range"
    return {r with relax := false}
  return (placed,code ++ adjustments id (entries kept),kept)

end LinkReference.Arch.Frame
