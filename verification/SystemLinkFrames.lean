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

/-- The relocations before `stop`, from number `next` on, and the number
after them. The first lies at `first` or later. Assemblers write them in
address order. -/
def relocsIn (c : Contribution) (first stop next : Nat) (out : Array Reloc := #[]) : Result (Array Reloc × Nat) :=
  if h : next < c.relocs.size ∧ c.relocs[next]!.offset < stop then do
    let r := c.relocs[next]!
    require (first ≤ r.offset) "relocated .eh_frame header"
    relocsIn c first stop (next+1) (out.push r)
  else return (out,next)
termination_by c.relocs.size-next
decreasing_by omega

/-- The relocations from number `next` on are in order, the first at `low` or later. -/
def ordered (c : Contribution) (low next : Nat) : Bool :=
  if h : next < c.relocs.size then low ≤ c.relocs[next]!.offset && ordered c c.relocs[next]!.offset (next+1) else true
termination_by c.relocs.size-next
decreasing_by omega

/-- The records from position `p` on. `next` is the number of the next
relocation. -/
def recordsFrom (c : Contribution) (m : Machine) (p next : Nat) (out : Array Record) : Result (Array Record) :=
  if _ : p < c.data.size then do
    let b := c.data
    require (p+4 ≤ b.size) "truncated .eh_frame record"
    let len := m.read b p 4
    if len == 0 then
      require (ordered c p next) "unsorted .eh_frame relocations"
      return out
    else
      require (len ≥ 4 && len < 0xfffffff0 && p+4+len ≤ b.size) "invalid .eh_frame record"
      let id := m.read b (p+4) 4
      require (id ≤ p+4) "invalid CIE pointer"
      let (relocs,next) ← relocsIn c (p+8) (p+4+len) next
      recordsFrom c m (p+4+len) next (out.push ⟨p,4+len,if id == 0 then none else some (p+4-id),relocs⟩)
  else do
    require (next == c.relocs.size) "unsorted .eh_frame relocations"
    return out
termination_by c.data.size-p
decreasing_by omega

def leb (b : ByteArray) (p : Nat) : Nat × Nat :=
  let x := bytes b p
  if h : x < 128 ∨ p ≥ b.size then (x,p+1) else
    let (v,q) := leb b (p+1)
    (x%128+128*v,q)
termination_by b.size-p
decreasing_by omega

def pointerSize (m : Machine) (encoding : Nat) : Option Nat :=
  match encoding%16 with
  | 0 => some m.word
  | 4 | 12 => some 8
  | 3 | 11 => some 4
  | 2 | 10 => some 2
  | _ => none

/-- The bytes up to a zero. -/
def text (b : ByteArray) (p : Nat) : List Nat :=
  if h : p < b.size ∧ bytes b p ≠ 0 then bytes b p :: text b (p+1) else []
termination_by b.size-p
decreasing_by omega

/-- The place behind a number that starts at `p`, ends before `stop` and has at most `n` bytes. -/
def past (b : ByteArray) (stop : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, p => if p < stop then if bytes b p < 128 then some (p+1) else past b stop n (p+1) else none

/-- The place behind the number of the register with the return address. -/
def pastRegister (b : ByteArray) (stop version q : Nat) : Option Nat :=
  if version == 1 then if q < stop then some (q+1) else none else past b stop 9 q

/-- The fields of these letters of a CIE, from `q` on, end by `stop`. -/
def lettersFit (b : ByteArray) (m : Machine) (stop : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c::cs, q =>
    match Char.ofNat c with
    | 'R' | 'L' => q < stop && lettersFit b m stop cs (q+1)
    | 'P' => q < stop && match pointerSize m (bytes b q) with
      | some n => q+1+n ≤ stop && lettersFit b m stop cs (q+1+n)
      | none => false
    | 'S' | 'B' => lettersFit b m stop cs q
    | _ => false

/-- A reader finds all that the header at `p` has to say before `stop`. If a field is missing, GNU ld and Bald write no search table and LLD refuses the file.
If only the size of the letters' data is wrong, Bald does the same, and GNU ld and LLD copy a record that no unwinder can use. No assembler writes such
headers, and their numbers fit in nine bytes. -/
def readable (b : ByteArray) (m : Machine) (p stop : Nat) : Bool := (do
  let version := bytes b (p+8)
  let letters := text b (p+9)
  let q := p+9+letters.length+1
  guard ((version == 1 || version == 3) && q ≤ stop)
  let q ← past b stop 9 q
  let q ← past b stop 9 q
  let q ← pastRegister b stop version q
  match letters with
  | [] => return true
  | z::cs =>
    guard (Char.ofNat z == 'z')
    let size := (leb b q).1
    let q ← past b stop 9 q
    return q+size ≤ stop && lettersFit b m (q+size) cs q).getD false

/-- Split a section at the length words. A zero word ends the list for the
unwinder. No linker makes code unwindable whose record follows one: Bald in
GNU mode warns and drops these records, as here, GNU ld warns and copies the
section as it is, without a search table, and LLD refuses the file. `ld.lld -r`
writes such a section if `crtend.o` is not the last input. The writer adds
a zero word at the end. -/
def records (c : Contribution) (m : Machine := .x86) : Result (Array Record) := do
  let out ← recordsFrom c m 0 0 #[]
  for r in out do
    if let some at_ := r.cie then
      require (out.any fun x => x.start == at_ && x.cie.isNone) "missing CIE"
    else require (readable c.data m r.start (r.start+r.size)) "damaged CIE"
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

/-- The encoding of code addresses that these letters of a CIE give, whose
data starts at `q`. The last `R` counts, as for the unwinder. -/
def lettersEncoding (b : ByteArray) (m : Machine) : List Nat → Nat → Nat → Result Nat
  | [], _, enc => return enc
  | c::cs, q, enc =>
    match Char.ofNat c with
    | 'R' => lettersEncoding b m cs (q+1) (bytes b q)
    | 'L' => lettersEncoding b m cs (q+1) enc
    | 'P' => do
      let some n := pointerSize m (bytes b q) | throw "unsupported personality encoding"
      lettersEncoding b m cs (q+1+n) enc
    | 'S' | 'B' => lettersEncoding b m cs q enc
    | _ => throw "unsupported CIE augmentation"

/-- The encoding of code addresses requested by the CIE at `p`. -/
def encoding (b : ByteArray) (p : Nat) (m : Machine := .x86) : Result Nat := do
  let version := bytes b (p+8)
  require (version == 1 || version == 3) "unsupported CIE version"
  match text b (p+9) with
  | [] => return 0
  | z::cs =>
    require (Char.ofNat z == 'z') "unsupported CIE augmentation"
    let q := (leb b (p+9+cs.length+2)).2
    let q := (leb b q).2
    let q := if version == 1 then q+1 else (leb b q).2
    lettersEncoding b m cs (leb b q).2 0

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
