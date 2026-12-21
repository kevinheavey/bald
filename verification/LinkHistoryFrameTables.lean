import LinkUnwind
import LinkReferenceArchFrames

/-! A replacement can append a second copy of a CIE and retire an old
FDE by clearing its range. Read the actual backward links. Keep the
augmentation byte and all instruction bytes, including padding. -/
namespace LinkHistoryFrames
open LinkObjects LinkObjects.Unwind LinkReference.Arch Relr.Elf

structure Entry where
  row : Row
  format : Frame.Format
  instructions : List Nat

/-- Check the entire section, including records not reached by the
search table. A zero range never contributes a live record. -/
def scan (machine : Nat) (b : ByteArray) (t : Table) (retirement : Bool) :
    ResultOf (List Entry) := do
  need ((machine == 183 || machine == 243) && t.offset+t.size ≤ b.size)
    "unsupported frame table"
  let mut off := 0
  let mut headers : List (Nat × Frame.Format) := []
  let mut entries := []
  for _ in [:t.size/20+1] do
    let p := t.offset+off
    if off+4 == t.size then
      need (number b p 4 == 0 && !entries.isEmpty) "empty or unterminated frame stream"
      return entries.reverse
    let size := number b p 4 + 4
    need (20 ≤ size && size%4 == 0 && off+size+4 ≤ t.size) "invalid frame extent"
    let back := number b (p+4) 4
    if back == 0 then
      need (size == 20) "invalid frame CIE size"
      let some fmt := [Frame.Format.llvm,.gnu].find? fun f =>
          Relr.Store.read (bytes b) p size == Frame.cie machine f
        | throw "unsupported frame CIE"
      headers := (off,fmt) :: headers
    else
      need (back ≤ off+4 && number b (p+16) 1 == 0) "invalid frame backlink or augmentation"
      let some fmt := headers.lookup (off+4-back) | throw "frame backlink misses CIE"
      let pc ← Unwind.relative b (p+8) (t.address+off+8)
      let len := number b (p+12) 4
      need (len < 2^31 && (retirement || 0 < len)) "bad live frame range"
      if len > 0 then
        let row := Row.mk ⟨pc,len⟩ (t.address+off)
        entries := Entry.mk row fmt (Relr.Store.read (bytes b) (p+16) (size-16)) :: entries
    off := off+size
  throw "missing frame terminator"

/-- Translate both initial PCs to the same origin without unsigned
subtraction. FDE and CIE addresses can be unrelated across the files. -/
def view (bias : Nat) (e : Entry) :=
  (e.row.span.start+bias,e.row.span.size,e.format,e.instructions)

structure Directory where
  table : Table
  entries : List Entry
  index : List Row

def directory (machine : Nat) (b : ByteArray) : ResultOf Directory := do
  let f ← Objects.readInfoFor 8 2 machine b
  let (t,h) ← Unwind.locations b f
  let es ← scan machine b t true
  let idx ← Unwind.readIndex b t h (es.map Entry.row) true
  need (decide (idx.Perm (es.map Entry.row) ∧ idx.Pairwise Before))
    "unwind index misses live frames or overlaps"
  return ⟨t,es,idx⟩

theorem directory_checked {machine b d} (ok : directory machine b = .ok d) :
    scan machine b d.table true = .ok d.entries ∧
    d.index.Perm (d.entries.map Entry.row) ∧ d.index.Pairwise Before := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨⟨_,_⟩,_,more⟩ := bind_read more
  obtain ⟨_,read,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,check,last⟩ := bind_read more
  cases last
  exact ⟨read,of_decide_eq_true (LinkObjects.checked check)⟩

end LinkHistoryFrames
