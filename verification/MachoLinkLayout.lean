import MachoLinkPlan
import MachoLinkImage
import MachoLinkTablesStubs
import CoreLinkLayout

/-! Give every piece, cell and stub its address. -/
namespace MachoLink
open CoreLink
open Std

deriving instance DecidableEq for OutputSection
deriving instance DecidableEq for OutputSymbol
deriving instance DecidableEq for Dependency
deriving instance DecidableEq for Export

/-- An output section. Its address is known once it is in a `Layout`. -/
structure Part where
  segment : String
  name : String
  flags : Nat
  align : Nat
  size : Nat := 0
  reserved1 : Nat := 0
  reserved2 : Nat := 0
  /-- With their offsets, which increase. -/
  pieces : Array (Nat × Nat) := #[]
  /-- Groups of thunks between the pieces: their offsets, and where each thunk jumps. -/
  islands : Array (Nat × Array Referent) := #[]
  deriving Inhabited

def Part.type (p : Part) : Nat := p.flags%256
def Part.zero (p : Part) : Bool := [1,0x12].contains p.type
def Part.code (p : Part) : Bool := p.flags &&& 0x80000400 != 0

structure Layout where
  base : Nat
  /-- Bytes of the header, the load commands and the space after them. -/
  headers : Nat
  parts : Array Part
  /-- One for each part. -/
  sections : Array OutputSection
  /-- Without `__LINKEDIT`. -/
  segments : Array Segment
  /-- The address of each piece in the output. -/
  places : Array (Option Nat)
  /-- The addresses of the thunks that jump to each symbol. -/
  thunks : HashMap Referent (List Nat) := {}
  /-- Where `__LINKEDIT` starts, in memory and in the file. -/
  address : Nat
  offset : Nat
  deriving Inhabited

namespace Layout

/-- Three arm64 instructions. -/
def thunkSize : Nat := 12

/-- Contents that only need to change before the program starts. -/
def constant : List String :=
  ["__const","__cfstring","__mod_init_func","__mod_term_func","__objc_classlist","__objc_nlclslist","__objc_catlist",
    "__objc_nlcatlist","__objc_protolist","__objc_imageinfo"]

/-- The output section of a piece. Older compilers gave weak definitions
sections of their own. An input section of non-lazy pointers has fixups like any other data. -/
def target (protects : Bool) (p : Piece) : String × String :=
  match p.segment, p.name with
  | "__TEXT","__textcoal_nt" => ("__TEXT","__text")
  | "__TEXT","__const_coal" => ("__TEXT","__const")
  | "__DATA","__datacoal_nt" => ("__DATA","__data")
  | s, n =>
    let n := if p.flags%256 == 6 then "__nl_symbol_ptr" else n
    (if protects && s == "__DATA" && constant.contains n then "__DATA_CONST" else s,n)

/-- S_COALESCED is only about how to link, and so is S_NON_LAZY_SYMBOL_POINTERS here. -/
def plainFlags (flags : Nat) : Nat := if [0xb,6].contains (flags%256) then flags-flags%256 else flags

/-- The type and attributes of a section made from two others. It is pure
code only if both are. -/
def merge (name : String) (a b : Nat) : Result Nat := do
  let type ← if a%256 == b%256 then pure (a%256) else do
    require ([a,b].all fun f => [0,1,2,3,4,5,0xe].contains (f%256)) s!"section {name} has different types"
    pure 0
  let pure_ := a &&& b &&& 0x80000000
  return type+((a ||| b) &&& 0x7fffff00)+pure_

/-- The first offset from `p` that is `start` modulo `align`. -/
def fit (p start align : Nat) : Nat :=
  let residue := start%align
  if p ≤ residue then residue else Layout.alignUp (p-residue) align+residue

def Part.push (p : Part) (i : Nat) (x : Piece) : Result Part := do
  let align := max x.align 1
  require (2^align.log2 == align) "an alignment is not a power of two"
  let at_ := fit p.size x.start align
  return { p with flags := ← merge s!"{p.segment},{p.name}" p.flags (plainFlags x.flags), align := max p.align align
                  size := at_+x.size, pieces := p.pieces.push (i,at_) }

/-- The live pieces by section, in the order in which the sections first occur. -/
def gather (x : Plan) (protects : Bool) : Result (Array Part) := do
  let mut parts : Array Part := #[]
  let mut index : HashMap (String × String) Nat := {}
  for i in [0:x.pieces.all.size] do
    if !x.live[i]! then continue
    let p := x.pieces.all[i]!
    let key := target protects p
    let k ← match index[key]? with
      | some k => pure k
      | none =>
        index := index.insert key parts.size
        parts := parts.push { segment := key.1, name := key.2, flags := plainFlags p.flags, align := if p.isFrame then 8 else 1 }
        pure (parts.size-1)
    parts := parts.set! k (← Part.push parts[k]! i p)
  return parts

/-- Sections that the linker makes. -/
def made (x : Plan) (protects : Bool) (unwind : Nat) : List Part :=
  let stubs := x.stubs.all.size
  let slots := x.slots.all.size
  let threads := x.threads.all.size
  let size := Tables.stubSize x.job.arch
  let parts : List Part := [
    { segment := "__TEXT", name := "__stubs", flags := 0x80000408, align := 4, size := size*stubs, reserved2 := size },
    { segment := if protects then "__DATA_CONST" else "__DATA", name := "__got", flags := 6, align := 8, size := 8*slots
      reserved1 := stubs },
    { segment := "__DATA", name := "__thread_ptrs", flags := 0x14, align := 8, size := 8*threads, reserved1 := stubs+slots },
    { segment := "__TEXT", name := "__unwind_info", flags := 0, align := 4, size := unwind }]
  parts.filter (·.size != 0)

def segmentRank : String → Nat
  | "__TEXT" => 0
  | "__DATA_CONST" => 1
  | "__DATA" => 2
  | _ => 3

/-- The header stays close to the code, the thread-local data in one
piece, and zeros at the end, where the file does not store them. -/
def rank (p : Part) : Nat :=
  if p.segment == "__TEXT" then
    match p.name with
    | "__text" => 0
    | "__stubs" => 2
    | "__unwind_info" => 4
    | "__eh_frame" => 5
    | _ => if p.code then 1 else 3
  else
    match p.type with
    | 0x13 => 1
    | 0x11 => 2
    | 0x12 => 3
    | 1 => 4
    | _ => 0

/-- The template for new threads is copied as a whole, so that the copy has to be
aligned as its strictest part needs. -/
def alignTemplate (parts : List Part) : List Part :=
  let thread := fun (p : Part) => [0x11,0x12].contains p.type
  let align := (parts.filter thread).foldl (fun a p => max a p.align) 1
  let first := (parts.find? thread).map (·.name)
  parts.map fun p => if thread p && some p.name == first then { p with align } else p

def order (parts : List Part) : List Part :=
  -- Other segments follow in the order in which they occur.
  let names := parts.map (·.segment) |>.eraseDups
  let key := fun (p : Part) => (segmentRank p.segment,names.idxOf p.segment,rank p)
  alignTemplate (parts.mergeSort fun a b =>
    let (a1,a2,a3) := key a
    let (b1,b2,b3) := key b
    a1 < b1 || a1 == b1 && (a2 < b2 || a2 == b2 && a3 ≤ b3))

def arrange (x : Plan) (unwind : Nat) : Result (Array Part) := do
  let protects := Options.protects x.job.platform
  let all := order ((← gather x protects).toList ++ made x protects unwind)
  for p in all do
    require (p.segment == "__TEXT" || !p.code) s!"{p.segment},{p.name}: code outside __TEXT is unsupported"
    require (!["__PAGEZERO","__LINKEDIT"].contains p.segment) s!"{p.segment},{p.name}: the segment is reserved"
  return all.toArray

/-- Pages of a segment: VM_PROT_READ is 1, WRITE 2 and EXECUTE 4. -/
def segment (name : String) (address size offset stored : Nat) : Segment :=
  let text := name == "__TEXT"
  let zero := name == "__PAGEZERO"
  let write := !text && !zero && name != "__LINKEDIT"
  { region := ⟨name,address,size,offset,stored,!zero,write,text⟩
    maximum := if zero then 0 else if text then 5 else if write then 3 else 1
    -- SG_READ_ONLY: dyld protects the segment after it has filled it in.
    flags := if name == "__DATA_CONST" then 0x10 else 0 }

/-- Give addresses to the parts, which are in the order of their segments. -/
def make (x : Plan) (parts : Array Part) (headers : Nat) : Layout := Id.run do
  let program := x.job.options.kind == .program
  let base := if program then 0x100000000 else 0
  let mut segments := if program then #[segment "__PAGEZERO" 0 base 0 0] else #[]
  let mut sections : Array OutputSection := #[]
  let mut places := Array.replicate x.pieces.all.size none
  let mut thunks : HashMap Referent (List Nat) := {}
  let mut address := base
  let mut offset := 0
  for name in ("__TEXT" :: (parts.toList.map (·.segment))).eraseDups do
    let start := address
    let mut at_ := if name == "__TEXT" then base+headers else start
    let mut stored := at_
    for p in parts do
      if p.segment != name then continue
      at_ := Layout.alignUp at_ p.align
      sections := sections.push ⟨p.segment,p.name,at_,p.size,if p.zero then 0 else offset+(at_-start),p.align,p.flags,p.reserved1,p.reserved2⟩
      for (i,k) in p.pieces do places := places.set! i (some (at_+k))
      for (k,targets) in p.islands do
        for r in targets, i in [0:targets.size] do thunks := thunks.insert r ((at_+k+thunkSize*i) :: thunks.getD r [])
      at_ := at_+p.size
      if !p.zero then stored := at_
    let size := Layout.alignUp (max (at_-start) 1) x.job.arch.page
    let inFile := Layout.alignUp (stored-start) x.job.arch.page
    segments := segments.push (segment name start size offset inFile)
    address := start+size
    offset := offset+inFile
  return { base, headers, parts, sections, segments, places, thunks, address, offset }

def find? (l : Layout) (segment name : String) : Option OutputSection :=
  l.sections.find? fun s => s.segment == segment && s.name == name

/-- The sections that dyld copies for each thread, from the first to the last. -/
def template (l : Layout) : Option (Int × Int) :=
  let parts := l.sections.toList.filter fun s => [0x11,0x12].contains (s.flags%256)
  match parts.head?, parts.getLast? with
  | some a, some b => some (a.address,b.address+b.size)
  | _, _ => none

end Layout
end MachoLink
