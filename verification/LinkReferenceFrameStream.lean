import LinkReferenceCfaRows
import LinkReferenceUnwind
import LinkReferenceStripped

/-! Recover the compact x86-64 zR stream without section or symbol
headers. The directory, the physical walk and the original live
records must all agree. A GNU ld stream can end exactly at the end
of its file-backed LOAD instead of including a terminator. -/
namespace LinkReference.Frames.Stream
open LinkObjects LinkObjects.Unwind LinkLayout Relr.Elf Relr.Mapping

def address (b : ByteArray) (pos base : Nat) : ResultOf Nat := do
  let v := (base : Int) + Form.signed.extend (number b pos 4)
  need (0 ≤ v && v < 2^64) "unwind address overflow"
  return v.toNat

/-- `shared` is `LinkOptions.sharedCode`: the load can be that of the code. -/
def readonly (b : ByteArray) (p n : Nat) (shared : Bool := false) : ResultOf Table := do
  let some h := (loads b).find? (fun h => hit p h.segment)
    | throw "missing unwind load"
  let some off := mapRange (segments b) b.size p n | throw "unmapped unwind data"
  need (h.flags == 4 || (shared && h.flags == 5)) "expected read-only unwind data"
  return ⟨p,off,h.segment.vaddr+h.segment.filesz-p⟩

structure Regions where
  frame : Table
  index : Table

structure Snapshot where
  tables : Tables
  regions : Option Regions

def walk (b : ByteArray) (base count : Nat) (shared : Bool := false) : ResultOf (List Unwind.Row × Table) := do
  let t ← readonly b base 24 shared
  need (t.offset+t.size ≤ b.size && Cfi.isCie b t.offset) "invalid initial unwind CIE"
  let mut off := 24
  let mut cies := [0]
  let mut empty := true
  let mut left := count
  let mut rows := []
  -- A nonempty group has at least one FDE, so there are at most
  -- count CIEs. Do not let a broken size field drive the loop.
  for _ in [:2*count] do
    if left == 0 then
      if off == t.size then return (rows.reverse,{t with size := off})
      need (off+4 ≤ t.size && number b (t.offset+off) 4 == 0) "unterminated unwind stream"
      return (rows.reverse,{t with size := off+4})
    let p := t.offset+off
    let n := number b p 4 + 4
    need (n ≥ 20 && n%4 == 0 && off+n ≤ t.size) "bad unwind record extent"
    let back := number b (p+4) 4
    if back == 0 then
      need (!empty && n == 24 && Cfi.isCie b p) "invalid shared unwind CIE"
      cies := off :: cies
      empty := true
    else
      need (back ≤ off+4 && cies.contains (off+4-back) && number b (p+16) 1 == 0)
        "invalid unwind backlink or augmentation"
      let pc ← address b (p+8) (base+off+8)
      let size := number b (p+12) 4
      need (size > 0 && size < 2^31) "invalid unwind PC range"
      rows := Unwind.Row.mk ⟨pc,size⟩ (base+off) :: rows
      empty := false
      left := left-1
    off := off+n
  throw "missing unwind records"

/-- After dropping the last FDE, ld.bfd can omit the count and
table encodings and point one past the load. LLD keeps a CIE and
a terminator with a zero count. No record may follow that CIE. -/
private def empty (b : ByteArray) (h : Program) (shared : Bool) : ResultOf Unit := do
  let g := h.segment
  let t ← readonly b g.vaddr g.filesz shared
  let tag := number b t.offset 4
  need (g.filesz == g.memsz && t.offset == g.offset && h.flags == 4 &&
    ((tag == 0xffff1b01 && (g.filesz == 8 || g.filesz == 12)) ||
      (tag == 0x3b031b01 && g.filesz == 12 && number b (t.offset+8) 4 == 0)))
    "expected an empty unwind index"
  let base ← address b (t.offset+4) (g.vaddr+4)
  need (base ≥ g.vaddr+g.filesz) "overlapping empty frame stream"
  if base == g.vaddr+t.size then return ()
  let slice ← readonly b base 4 shared
  if number b slice.offset 4 == 0 then return ()
  need (slice.size ≥ 28 && Cfi.isCie b slice.offset && number b (slice.offset+24) 4 == 0)
    "expected no live frames"

def read (b : ByteArray) (count : Nat) (shared : Bool := false) : ResultOf Snapshot := do
  need (Stripped.bounded b && layoutOk (segments b) b.size) "invalid ELF load map"
  let indexes := (loads b).filter (·.segment.kind == 0x6474e550)
  if count == 0 && indexes.isEmpty then return ⟨⟨[],[]⟩,none⟩
  let [h] := indexes | throw "expected one unwind index"
  if count == 0 then
    empty b h shared
    return ⟨⟨[],[]⟩,none⟩
  let g := h.segment
  let n := 12+count*8
  let t ← readonly b g.vaddr n shared
  need (g.filesz == n && g.memsz == n && h.flags == 4 && t.offset == g.offset &&
    number b t.offset 4 == 0x3b031b01 && number b (t.offset+8) 4 == count)
    "invalid unwind index"
  let base ← address b (t.offset+4) (g.vaddr+4)
  let (rows,frame) ← walk b base count shared
  need (base+frame.size ≤ g.vaddr || g.vaddr+n ≤ base) "overlapping unwind stream and header"
  let keys ← (List.range count).mapM fun i => do
    let p := t.offset+12+8*i
    let pc ← address b p g.vaddr
    let ptr ← address b (p+4) g.vaddr
    let some r := rows.find? (·.fde == ptr) | throw "unwind index does not point at an FDE"
    need (pc == r.span.start) "unwind key disagrees with FDE"
    return r
  return ⟨⟨rows,keys⟩,some ⟨frame,{t with size := n}⟩⟩

def readWithProof (b : ByteArray) (count : Nat) (shared : Bool := false) :
    ResultOf {s // read b count shared = .ok s} :=
  match read b count shared with
  | .error e => .error e
  | .ok t => .ok ⟨t,rfl⟩

/-- Fetch the program using the length field at the FDE's virtual
address. Read the complete instruction extent, even past the last
location change. The caller has already checked the record boundary. -/
def instructions (b : ByteArray) (r : Unwind.Row) : Option (List Nat) := do
  let n := Relr.value (← (memory b r.fde 4).mapM id)
  guard (16 ≤ n ∧ n+4 ≤ b.size)
  (memory b (r.fde+16) (n-12)).mapM id

/-- An opaque program must be byte-identical. Allow a four-byte change
of alignment padding only if both complete programs decode to the same
instructions. A zero at the end of a ULEB operand is not a NOP. -/
def Preserved (input actual : List Nat) :=
  actual = input ∨
    ((actual = input ++ List.replicate 4 0 ∨ input = actual ++ List.replicate 4 0) ∧
     (Cfa.program input).isSome = true ∧ Cfa.program actual = Cfa.program input)

def Matches (b : ByteArray) (input : List Nat) (r : Unwind.Row) :=
  let out := instructions b r
  out.isSome = true ∧ ∀ actual ∈ out, Preserved input actual

/-- Select a frame by its actual index key, fetch its loaded bytes and
interpret the rule at the instruction offset in this image. -/
def rules (b : ByteArray) (index : List Unwind.Row) (pc : Nat) : Option Cfa.Row := do
  let r ← search index pc
  let ops ← Cfa.program (← instructions b r)
  Cfa.lookup ops r.span.size (pc-r.span.start)

def Correct (b : ByteArray) (wanted : List Frames.Live) (t : Tables) :=
  Consistent (wanted.map Frames.Live.span) t ∧
  ∀ x ∈ wanted, ∃ r ∈ t.frames, r.span = x.span ∧ Matches b x.instructions r

instance (b wanted t) : Decidable (Correct b wanted t) := by
  unfold Correct Matches Preserved
  infer_instance

end LinkReference.Frames.Stream
