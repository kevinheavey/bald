import LinkReferenceElf
import LinkUnwind

/-! Shared CIEs, a physical stream of the surviving variable-length
FDEs, and a separate binary search table in order of placed PC. -/
namespace LinkReference.Frames
open LinkObjects LinkObjects.Unwind LinkPlan LinkLayout Relr.Elf Relr.Elf.Objects

structure Record where
  code : Nat
  addend : Nat
  len : Nat
  instructions : List Nat

/-- The input reader has checked the entire CIE/FDE chain, including
the PC32 relocation and local section symbol for each record. -/
def read (files : List ByteArray) (p : Part) : ResultOf (List Record) := do
  need p.labels.isEmpty "named frame contribution cannot be compacted"
  let idx := p.block.id / LinkIndex.stride
  let some b := files[idx]? | throw "missing frame input"
  let f ← readInfoAs 8 1 b
  let some s := f.sections[p.block.id % LinkIndex.stride]? | throw "missing frame section"
  let ps := rowOffsets f s
  need (Cfi.valid b f s ps) "invalid frame records"
  ps.mapM fun pos => do
    let off := number b pos 8 - 8
    let some sym := f.symbols[number b (pos+12) 4]? | throw "missing frame target"
    let n := Cfi.stop b s off - (off+16)
    return ⟨sym.sect + LinkIndex.stride * idx,number b (pos+16) 8,number b (s.start+off+12) 4,
      Relr.Store.read (bytes b) (s.start+off+16) n⟩

structure Live where
  span : Span
  instructions : List Nat

def retain (l : Layout) (r : Record) : Option Live := do
  let code ← l.find? (fun b => b.id == r.code)
  return ⟨⟨code.address+r.addend,r.len⟩,r.instructions⟩

def relative (dest base : Nat) : ResultOf Nat := do
  let delta := (dest : Int) - base
  need (-2147483648 ≤ delta && delta < 2147483648) "unwind displacement out of range"
  return Form.signed.bits delta

structure Contribution where
  sections : List AllocSection := []
  programs : List Program := []
  cells : List Cell := []
  size : Nat := 0

def index (rows : List Unwind.Row) := rows.mergeSort fun x y => x.span.start ≤ y.span.start

structure Group where
  cie : List Nat
  records : List Live

/-- The staging buffer stores the records and index consecutively.
Their virtual addresses may be independent in the final image. -/
structure Encoded where
  cells : List Cell := []
  records : Nat := 0
  table : Nat := 0

def encodeGroups (base file : Nat) (groups : List Group) (indexAddr : Option Nat) :
    ResultOf Encoded := do
  let mut cells : Array Cell := #[]
  let mut off := 0
  let mut rows := []
  for group in groups do
    if group.records.isEmpty then continue
    let origin := off
    cells := cells ++ (literalCells (file+off) group.cie).toArray
    off := off+group.cie.length
    for r in group.records do
      let pc ← relative r.span.start (base+off+8)
      let size := 16+r.instructions.length
      let p := file+off
      cells := cells.push ⟨p,4,size-4⟩ |>.push ⟨p+4,4,off+4-origin⟩ |>.push ⟨p+8,4,pc⟩
        |>.push ⟨p+12,4,r.span.size⟩
      cells := cells ++ (literalCells (p+16) r.instructions).toArray
      rows := Unwind.Row.mk r.span (base+off) :: rows
      off := off+size
  if rows.isEmpty then return {}
  cells := cells.push ⟨file+off,4,0⟩
  let start := off+4
  let hdr := indexAddr.getD (base+start)
  let p := file+start
  let table := index rows
  need (decide (table.Pairwise Before)) "overlapping unwind ranges"
  let back ← relative base (hdr+4)
  cells := cells.push ⟨p,4,0x3b031b01⟩ |>.push ⟨p+4,4,back⟩ |>.push ⟨p+8,4,table.length⟩
  for (i,r) in table.indexed do
    let key ← relative r.span.start hdr
    let ptr ← relative r.fde hdr
    cells := cells.push ⟨p+12+8*i,4,key⟩ |>.push ⟨p+16+8*i,4,ptr⟩
  return ⟨cells.toList,start,12+8*table.length⟩

/-- The default layout places both synthetic sections in one read-only LOAD. -/
def writeGroups (base file : Nat) (groups : List Group) : ResultOf Contribution := do
  let enc ← encodeGroups base file groups none
  let start := enc.records
  if start == 0 then return {}
  let hdr := base+start
  let p := file+start
  let count := enc.table
  let total := start+count
  let sections := [AllocSection.mk (".eh_frame".toList.map Char.toNat) false 2 base file start 8 none (.input false) 0,
    ⟨".eh_frame_hdr".toList.map Char.toNat,false,2,hdr,p,count,4,none,.input false,0⟩]
  let ph := [Program.linear ⟨1,file,base,total,total⟩ 4 page,
    Program.linear ⟨0x6474e550,p,hdr,count,count⟩ 4 4]
  return ⟨sections,ph,enc.cells,total⟩

def write (base file : Nat) (records : List Live) : ResultOf Contribution :=
  writeGroups base file [⟨Cfi.cie,records⟩]

def check (wanted : List Span) (b : ByteArray) (dynamic := false) : Bool :=
  if wanted.isEmpty then true else
  match output b true dynamic with
  | .error _ => false
  | .ok t => decide (Consistent wanted t)

end LinkReference.Frames
