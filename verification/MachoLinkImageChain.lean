import MachoLinkImageBytes

/-! Chained fixups: each pointer says what dyld puts there and how far
away the next one is. -/
namespace MachoLink.Image
open CoreLink

/-- DYLD_CHAINED_PTR_*. -/
inductive Format where
  /-- `offsets` says that a target counts from the header. -/
  | plain (offsets : Bool)
  /-- Signed pointers for arm64e, with 16 or 24 bits for an import. -/
  | signed (offsets : Bool) (ordinal : Nat)
  deriving DecidableEq, Repr, Inhabited

def Format.ofNumber (arch : Arch) : Nat → Result Format
  | 1 => ok .arm64e (.signed false 16)
  | 2 => plain (.plain false)
  | 6 => plain (.plain true)
  | 9 => ok .arm64e (.signed true 16)
  | 12 => ok .arm64e (.signed true 24)
  | n => .error s!"unknown chained pointer format {n}"
where
  ok (want : Arch) (f : Format) : Result Format := do
    require (arch = want) "a chained pointer format for another processor"
    return f
  plain (f : Format) : Result Format := do
    require (arch ≠ .arm64e) "a chained pointer format without signatures on arm64e"
    return f

def Format.stride : Format → Nat
  | .plain _ => 4
  | .signed _ _ => 8

/-- Bytes to the next pointer of the chain, or zero in the last one. -/
def Format.next (f : Format) (word : Nat) : Nat :=
  f.stride * match f with
    | .plain _ => bits word 51 12
    | .signed _ _ => bits word 51 11

structure Import where
  origin : Origin
  name : String
  addend : Int
  optional : Bool
  deriving DecidableEq, Repr, Inhabited

/-- What the word at `address` asks for. `base` is the header's address. -/
def Format.decode (f : Format) (base : Nat) (imports : Array Import) (address word : Nat) : Result Pointer := do
  let target := fun (offsets : Bool) (t : Nat) => if offsets then base+t else t
  let bind := fun (ordinal : Nat) (addend : Int) => do
    let some i := imports[ordinal]? | throw s!"the pointer at {address} has no import {ordinal}"
    return Word.bind i.origin i.name (i.addend+addend) i.optional
  let zero := fun (low n : Nat) =>
    require (bits word low n = 0) s!"the pointer at {address} has unknown bits"
  match f with
  | .plain offsets =>
    if bit word 63 then
      zero 32 19
      return { address, word := ← bind (bits word 0 24) (bits word 24 8) }
    else
      zero 44 7
      return { address, word := .rebase (target offsets (bits word 0 36)), high := bits word 36 8 }
  | .signed offsets ordinal =>
    let auth := fun (_ : Unit) => some ⟨bits word 49 2,bits word 32 16,bit word 48⟩
    match bit word 63, bit word 62 with
    | false, false =>
      return { address, word := .rebase (target offsets (bits word 0 43)), high := bits word 43 8 }
    | false, true =>
      zero ordinal (32-ordinal)
      let addend := bits word 32 19
      return { address, word := ← bind (bits word 0 ordinal) (if addend < 2^18 then addend else (addend : Int)-2^19) }
    | true, false => return { address, word := .rebase (base+bits word 0 32), auth := auth () }
    | true, true =>
      zero ordinal (32-ordinal)
      return { address, word := ← bind (bits word 0 ordinal) 0, auth := auth () }

/-- The words of one chain and their addresses. All lie on the page that
ends at `stop`. -/
def follow (b : ByteArray) (f : Format) (r : Region) (stop : Nat) : Nat → Nat → Result (List (Nat × Nat))
  | 0, address => .error s!"a chain has no end at {address}"
  | n+1, address => do
    require (address < stop) s!"a chain leaves its page at {address}"
    let some p := r.position address 8 | throw s!"no stored pointer at {address}"
    let word ← field b p 8
    if f.next word = 0 then return [(address,word)]
    return (address,word) :: (← follow b f r stop n (address+f.next word))

/-- An ordinal as chained imports and binding opcodes store it. -/
def origin : Int → Result Origin
  | .ofNat 0 => .ok .self
  | .ofNat (n+1) => .ok (.library n)
  | .negSucc 0 => .ok .main
  | .negSucc 1 => .ok .flat
  | .negSucc 2 => .ok .weak
  | n => .error s!"unknown library ordinal {n}"

private def readImport (b : ByteArray) (format names stop p : Nat) : Result Import := do
  let small := fun (n bits : Nat) => (if n > 2^bits-16 then (n : Int)-2^bits else n : Int)
  let word ← field b p 4
  match format with
  | 1 => return ⟨← origin (small (bits word 0 8) 8),← name b stop (names+bits word 9 23),0,bit word 8⟩
  | 2 => return ⟨← origin (small (bits word 0 8) 8),← name b stop (names+bits word 9 23),
      signed 4 (← field b (p+4) 4),bit word 8⟩
  | 3 =>
    require (bits word 17 15 = 0) "an import has unknown bits"
    return ⟨← origin (small (bits word 0 16) 16),← name b stop (names+(← field b (p+4) 4)),
      signed 8 (← field b (p+8) 8),bit word 16⟩
  | n => throw s!"unknown import format {n}"

/-- Zero for an unknown format, which `readImport` rejects. -/
private def importSize : Nat → Nat
  | 1 => 4
  | 2 => 8
  | 3 => 16
  | _ => 0

/-- The pointers of a segment, whose description starts at `p`. -/
private def segmentPointers (b : ByteArray) (v : View) (imports : Array Import) (stop p : Nat) (s : Segment) :
    Result (Nat × List Pointer) := do
  let count ← field b (p+20) 2
  let page := v.arch.page
  let r := s.region
  require (p+22+2*count ≤ stop ∧ 22+2*count ≤ (← field b p 4)) "truncated chain starts"
  require ((← field b (p+4) 2) = page) "chains use another page size"
  let number ← field b (p+6) 2
  let format ← Format.ofNumber v.arch number
  require (r.address = v.base+(← field b (p+8) 8)) s!"the chains of {r.name} start elsewhere"
  require ((← field b (p+16) 4) = 0) "chains of 64-bit pointers have a limit"
  require (count*page < r.size+page) s!"chains cover more pages than {r.name} has"
  let pages ← (List.range count).mapM fun i => do
    let start ← field b (p+22+2*i) 2
    if start = 0xffff then return []
    require (start < page) s!"a chain of {r.name} starts at {start}"
    let first := r.address+page*i
    let words ← follow b format r (first+page) (page/4+1) (first+start)
    words.mapM fun w => format.decode v.base imports w.1 w.2
  return (number,pages.flatten)

def chains (b : ByteArray) (v : View) (t : Table) : Result (Array Pointer) := do
  let stop := t.offset+t.size
  let word := fun i => field b (t.offset+4*i) 4
  require (stop ≤ b.size ∧ 28 ≤ t.size) "truncated chained fixups"
  require ((← word 0) = 0 ∧ (← word 6) = 0) "unknown version of chained fixups"
  let starts := t.offset+(← word 1)
  let imports := t.offset+(← word 2)
  let names := t.offset+(← word 3)
  let count ← word 4
  let format ← word 5
  require (starts ≤ imports ∧ imports+count*importSize format ≤ names ∧ names ≤ stop)
    "the tables of the chained fixups overlap"
  let imports' ← (List.range count).mapM fun i => readImport b format names stop (imports+i*importSize format)
  let segments := v.segments.toList
  require ((← field b starts 4) = segments.length) "chained fixups have another number of segments"
  let found ← segments.zipIdx.mapM fun (s,i) => do
    let offset ← field b (starts+4+4*i) 4
    if offset = 0 then return none
    return some (← segmentPointers b v imports'.toArray imports (starts+offset) s)
  let used := found.filterMap id
  require (used.all fun u => u.1 == (used.head?.map (·.1)).getD 0) "segments use different pointer formats"
  return (used.flatMap (·.2)).toArray

end MachoLink.Image
