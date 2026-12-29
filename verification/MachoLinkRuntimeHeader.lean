import MachoLinkRuntimeSearch
import MachoLinkView

/-! The load commands that lead to the runtime tables. The image checker
owns the meaning of the header, segments and pointers. This reads only
what the tables here need. -/
namespace MachoLink.Runtime
open CoreLink Relr.Elf

/-- A range of the file named by a load command. -/
structure Blob where
  offset : Nat
  size : Nat
  deriving Repr, Inhabited, DecidableEq

structure Header where
  arch : Arch
  kind : Nat
  flags : Nat
  /-- Address of the file's first byte, which `__unwind_info` and
  LC_FUNCTION_STARTS count from. -/
  base : Nat
  segments : Array Segment
  sections : Array OutputSection
  /-- The addresses that symbols name, without debugging entries. -/
  named : List Nat
  starts : Option Blob
  signature : Option Blob
  deriving Inhabited

def Header.kindExecute := 2
def Header.pie := 0x200000
def Header.threadLocals := 0x800000

def bit (flags mask : Nat) : Bool := flags &&& mask != 0

def sectionType (s : OutputSection) := s.flags%256

/-- S_ATTR_PURE_INSTRUCTIONS or S_ATTR_SOME_INSTRUCTIONS. -/
def isCode (s : OutputSection) : Bool := bit s.flags 0x80000400

/-- S_ZEROFILL, S_GB_ZEROFILL or S_THREAD_LOCAL_ZEROFILL. -/
def isZero (s : OutputSection) : Bool :=
  sectionType s == 1 || sectionType s == 12 || sectionType s == 18

def holds (s : OutputSection) (a : Nat) : Bool := s.address ≤ a && a < s.address+s.size

def readSegment (b : ByteArray) (p size : Nat) : Result (Segment × Array OutputSection) := do
  require (72 ≤ size) "truncated segment command"
  let count ← field b (p+64) 4
  require (72+80*count ≤ size) "sections outside the segment command"
  let initial ← field b (p+60) 4
  let region : Region := {
    name := text b (p+8) 16, address := ← field b (p+24) 8, size := ← field b (p+32) 8
    offset := ← field b (p+40) 8, stored := ← field b (p+48) 8
    read := bit initial 1, write := bit initial 2, execute := bit initial 4 }
  require (region.stored ≤ region.size && region.offset+region.stored ≤ b.size) s!"{region.name}: segment outside the file"
  let mut sections := #[]
  for i in [:count] do
    let q := p+72+80*i
    let s : OutputSection := {
      name := text b q 16, segment := text b (q+16) 16, address := ← field b (q+32) 8
      size := ← field b (q+40) 8, offset := ← field b (q+48) 4, align := 2^(← field b (q+52) 4)
      flags := ← field b (q+64) 4, reserved1 := ← field b (q+68) 4, reserved2 := ← field b (q+72) 4 }
    require (region.address ≤ s.address && s.address+s.size ≤ region.address+region.size)
      s!"{s.segment},{s.name}: section outside its segment"
    require (isZero s || s.size == 0 || region.position s.address s.size == some s.offset)
      s!"{s.segment},{s.name}: section and segment disagree about the file"
    sections := sections.push s
  return (⟨region,← field b (p+56) 4,← field b (p+68) 4⟩,sections)

/-- What the load commands so far say, and where the next one starts. -/
structure Header.Scan where
  segments : Array Segment := #[]
  sections : Array OutputSection := #[]
  named : Array Nat := #[]
  starts : Option Blob := none
  signature : Option Blob := none
  next : Nat := 32

/-- Take in one load command. All of them end before `stop`. -/
def Header.step (b : ByteArray) (stop : Nat) (x : Scan) : Result Scan := do
  let p := x.next
  let command ← field b p 4
  let size ← field b (p+4) 4
  require (8 ≤ size && p+size ≤ stop) "load command outside the header"
  let x := { x with next := p+size }
  match command with
  | 0x19 =>
    let (s,own) ← readSegment b p size
    return { x with segments := x.segments.push s, sections := x.sections ++ own }
  | 0x02 =>
    let first ← field b (p+8) 4
    let count ← field b (p+12) 4
    require (first+16*count ≤ b.size) "symbol table outside the file"
    let mut named := x.named
    for i in [:count] do
      -- N_STAB, then N_TYPE with N_SECT.
      let type := b.get! (first+16*i+4)
      if type &&& 0xe0 == 0 && type &&& 0x0e == 0x0e then
        named := named.push (number b (first+16*i+8) 8)
    return { x with named }
  | 0x26 =>
    require (x.starts.isNone && size == 16) "invalid LC_FUNCTION_STARTS"
    return { x with starts := some ⟨← field b (p+8) 4,← field b (p+12) 4⟩ }
  | 0x1d =>
    require (x.signature.isNone && size == 16) "invalid LC_CODE_SIGNATURE"
    return { x with signature := some ⟨← field b (p+8) 4,← field b (p+12) 4⟩ }
  | _ => return x

def Header.scan (b : ByteArray) (stop : Nat) : Nat → Scan → Result Scan
  | 0, x => .ok x
  | n+1, x => do scan b stop n (← step b stop x)

/-- The processor, by CPU_TYPE_* and its subtype. -/
def Header.machine (cpu subtype : Nat) : Result Arch :=
  match cpu with
  | 0x01000007 => .ok .x64
  | 0x0100000c => .ok (if subtype%2^24 == 2 then .arm64e else .arm64)
  | cpu => .error s!"unsupported CPU type {cpu}"

/-- What the load commands have said, if it fits together. -/
def Header.finish (b : ByteArray) (arch : Arch) (x : Scan) : Result Header := do
  let some first := x.segments.find? fun s => s.region.offset == 0 && s.region.stored != 0
    | throw "no segment maps the header"
  for blob in x.starts.toList ++ x.signature.toList do
    require (blob.size == 0 || x.segments.any fun s => s.region.name == "__LINKEDIT" &&
      s.region.offset ≤ blob.offset && blob.offset+blob.size ≤ s.region.offset+s.region.stored)
      "link-edit data outside __LINKEDIT"
  return {
    arch, kind := ← field b 12 4, flags := ← field b 24 4, base := first.region.address
    segments := x.segments, sections := x.sections, named := x.named.toList, starts := x.starts, signature := x.signature }

def Header.read (b : ByteArray) : Result Header := do
  require ((← field b 0 4) == 0xfeedfacf) "not a 64-bit little-endian Mach-O file"
  let arch ← machine (← field b 4 4) (← field b 8 4)
  let stop := 32+(← field b 20 4)
  finish b arch (← scan b stop (← field b 16 4) {})

/-- The one section with this name, if there is one. -/
def Header.section? (h : Header) (segment name : String) : Result (Option OutputSection) :=
  match h.sections.toList.filter fun s => s.segment == segment && s.name == name with
  | [] => .ok none
  | [s] => .ok (some s)
  | _ => .error s!"{segment},{name}: more than one section"

/-- Whether an address holds instructions. -/
def Header.code (h : Header) (a : Nat) : Bool := h.sections.any fun s => isCode s && holds s a

/-- The file position of `n` loaded bytes. -/
def Header.position (h : Header) (a n : Nat) : Option Nat :=
  h.segments.findSome? fun s => s.region.position a n

/-- What the pointer at an address holds once dyld is done. A program at a
fixed address may also store a pointer without telling dyld. -/
def Header.pointer (h : Header) (b : ByteArray) (pointers : List Pointer) (a : Nat) : Option Word :=
  match pointers.find? (·.address == a) with
  | some p => some p.word
  | none =>
    if h.kind == Header.kindExecute && !bit h.flags Header.pie then
      (h.position a 8).map fun p => .rebase (number b p 8)
    else none

end MachoLink.Runtime
