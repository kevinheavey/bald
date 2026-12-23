import SystemLinkInput

/-! Records of `.eh_frame`. A frame description follows the code that
it describes, so dropping a COMDAT copy also drops its record. The
rest of a record is copied without interpreting the unwind program. -/
namespace SystemLink.Frames
open Relr.Elf

structure Record where
  start : Nat
  size : Nat
  /-- Position of the CIE of a frame description, or none for a CIE. -/
  cie : Option Nat
  relocs : Array Reloc
  deriving Inhabited

def named (c : Contribution) := c.name == ".eh_frame"

/-- Split a section at the length words. Zero words end the list for the
unwinder and are left out here. The writer adds one at the end. -/
def records (c : Contribution) (m : Machine := .x86) : Result (Array Record) := do
  let number := m.read
  let b := c.data
  let mut out := #[]
  let mut p := 0
  let mut next := 0
  while p < b.size do
    require (p+4 ≤ b.size) "truncated .eh_frame record"
    let len := number b p 4
    if len == 0 then
      p := p+4
      continue
    require (len ≥ 4 && len < 0xfffffff0 && p+4+len ≤ b.size) "invalid .eh_frame record"
    let id := number b (p+4) 4
    require (id ≤ p+4) "invalid CIE pointer"
    let mut relocs := #[]
    -- Assemblers write these relocations in address order.
    while next < c.relocs.size && c.relocs[next]!.offset < p+4+len do
      let r := c.relocs[next]!
      require (p+8 ≤ r.offset) "relocated .eh_frame header"
      relocs := relocs.push r
      next := next+1
    out := out.push ⟨p,4+len,if id == 0 then none else some (p+4-id),relocs⟩
    p := p+4+len
  require (next == c.relocs.size) "unsorted .eh_frame relocations"
  for r in out do
    if let some at_ := r.cie then
      require (out.any fun x => x.start == at_ && x.cie.isNone) "missing CIE"
  return out

/-- The relocation that names the described code. -/
def Record.subject (r : Record) : Result Reloc :=
  match r.relocs.find? (·.offset == r.start+8) with
  | some x => .ok x
  | none => .error "frame description without a relocated address"

/-- The record has a header and lies in the section. -/
def within (c : Contribution) (r : Record) : Bool := 8 ≤ r.size && r.start+r.size ≤ c.data.size

/-- Whether a record is copied: a frame description that `keep` chooses, or a
header that one of those uses. -/
@[macro_inline] def stays (rs : Array Record) (keep : Record → Bool) : Record → Bool :=
  let live := rs.filter keep
  fun r => if r.cie.isSome then keep r else live.any (·.cie == some r.start)

/-- Copy the chosen records together. Moving a record changes its
distance to the CIE, which is the only field that needs rewriting. -/
def rebuild (c : Contribution) (rs : Array Record) (keep : Record → Bool) (m : Machine := .x86) : Contribution := Id.run do
  let mut data := ByteArray.empty
  let mut relocs := #[]
  let mut moved : List (Nat × Nat) := []
  for r in rs.filter (stays rs keep) do
    let start := data.size
    data := data ++ c.data.extract r.start (r.start+r.size)
    match r.cie with
    | none => moved := (r.start,start) :: moved
    | some old =>
      let distance := start+4-(moved.lookup old).getD 0
      data := (m.store 4 distance).copySlice 0 data (start+4) 4
    relocs := relocs ++ r.relocs.map fun x => {x with offset := x.offset-r.start+start}
  return {c with data, relocs, size := data.size, align := 1}

partial def leb (b : ByteArray) (p : Nat) : Nat × Nat :=
  let x := bytes b p
  if x < 128 || p ≥ b.size then (x,p+1) else
    let (v,q) := leb b (p+1)
    (x%128+128*v,q)

private def pointerSize (m : Machine) (encoding : Nat) : Option Nat :=
  match encoding%16 with
  | 0 => some m.word
  | 4 | 12 => some 8
  | 3 | 11 => some 4
  | 2 | 10 => some 2
  | _ => none

/-- The encoding of code addresses requested by the CIE at `p`. -/
def encoding (b : ByteArray) (p : Nat) (m : Machine := .x86) : Result Nat := do
  let version := bytes b (p+8)
  require (version == 1 || version == 3) "unsupported CIE version"
  let mut text := []
  let mut q := p+9
  while q < b.size && bytes b q != 0 do
    text := Char.ofNat (bytes b q) :: text
    q := q+1
  let mut chars := text.reverse
  if chars.isEmpty then return 0
  require (chars.head? == some 'z') "unsupported CIE augmentation"
  chars := chars.tail
  q := (leb b (q+1)).2
  q := (leb b q).2
  q := if version == 1 then q+1 else (leb b q).2
  q := (leb b q).2
  for c in chars do
    match c with
    | 'R' => return bytes b q
    | 'L' => q := q+1
    | 'P' =>
      let some n := pointerSize m (bytes b q) | throw "unsupported personality encoding"
      q := q+1+n
    | 'S' | 'B' => pure ()
    | _ => throw "unsupported CIE augmentation"
  return 0

/-- Read an absolute or PC-relative address at file position `p`
which the program sees at address `at_`. -/
def address (b : ByteArray) (enc p at_ : Nat) (m : Machine := .x86) : Result Nat := do
  let some n := pointerSize m enc | throw "unsupported frame address encoding"
  let raw := m.read b p n
  let signed := enc%16 ≥ 8 && raw ≥ 2^(8*n-1)
  let value := if signed then raw+m.space-2^(8*n) else raw
  match enc/16 with
  | 0 => return value%m.space
  | 1 => return (value+at_)%m.space
  | _ => throw "unsupported frame address encoding"

/-- The size of the described code, which follows its address. -/
def extent (b : ByteArray) (enc p : Nat) (m : Machine := .x86) : Result Nat := do
  let some n := pointerSize m enc | throw "unsupported frame address encoding"
  return m.read b (p+n) n

/-- Where the instructions of a frame description start, counted from the
record. Its header at `cie` says whether there is augmentation data. -/
def instructions (b : ByteArray) (cie enc p : Nat) (m : Machine := .x86) : Result Nat := do
  let some n := pointerSize m enc | throw "unsupported frame address encoding"
  let at_ := p+8+2*n
  if bytes b (cie+9) == 0 then return at_-p
  let (size,next) := leb b at_
  return next+size-p

/-- A frame description by address. -/
structure Row where
  code : Nat
  size : Nat
  record : Nat
  deriving Inhabited, DecidableEq, Repr

/-- Each frame description in the finished section. -/
def index (b : ByteArray) (off addr size : Nat) (m : Machine := .x86) : Result (Array Row) := do
  let number := m.read
  let mut out := #[]
  let mut p := off
  while p+8 ≤ off+size do
    let len := number b p 4
    if len == 0 then break
    let id := number b (p+4) 4
    if id != 0 then
      let enc ← encoding b (p+4-id) m
      out := out.push ⟨← address b enc (p+8) (addr+(p+8-off)) m,← extent b enc (p+8) m,addr+(p-off)⟩
    p := p+4+len
  return out

end SystemLink.Frames
