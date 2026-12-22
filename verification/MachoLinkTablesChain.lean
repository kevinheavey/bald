import MachoLinkTables
import Std.Data.HashMap

/-! Chained fixups, for LC_DYLD_CHAINED_FIXUPS. Each pointer that dyld must
fill in holds its own description and the distance to the next one on its
page. The table says where each page's chain starts and lists the imports.

The writer uses DYLD_CHAINED_PTR_64_OFFSET, or DYLD_CHAINED_PTR_ARM64E_USERLAND24
for arm64e. The reader also takes DYLD_CHAINED_PTR_64, which LLD writes. -/
namespace MachoLink.Tables
open CoreLink

/-- What the table needs to know about the image. -/
structure Image where
  arch : Arch
  /-- The address of the Mach-O header. -/
  base : Nat
  /-- Every segment, in the order of the load commands. -/
  segments : List Region
  deriving Inhabited

namespace Chain

/-- The type of a pointer's word. -/
structure Format where
  code : Nat
  arm64e : Bool
  /-- Distances to the next pointer count in units of this many bytes. -/
  stride : Nat
  /-- What targets count from. -/
  origin : Nat

def format (image : Image) : Format :=
  if image.arch = .arm64e then ⟨12,true,8,image.base⟩ else ⟨6,false,4,image.base⟩

def pageSize (image : Image) : Nat := if image.arch = .x64 then 4096 else 16384

def knownFormat (image : Image) : Nat → Result Format
  | 2 => .ok ⟨2,false,4,0⟩
  | 6 => .ok ⟨6,false,4,image.base⟩
  | 12 => .ok ⟨12,true,8,image.base⟩
  | n => .error s!"unknown pointer format {n}"

/-! Words -/

/-- A pointer's word without the link. -/
structure Slot where
  bind : Bool
  /-- The target's distance from the origin, or the number of the import. -/
  value : Nat
  high : Nat := 0
  addend : Int := 0
  auth : Option Auth := none
  deriving Repr

/-- The low 51 bits. -/
def payload (arm64e : Bool) (s : Slot) : Result (List (Nat × Nat)) :=
  match arm64e, s.bind, s.auth with
  | false, false, none => do
    require (s.addend = 0) "a rebase has an addend"
    return [(36,s.value),(8,s.high),(7,0)]
  | false, true, none => do
    require (s.high = 0 && 0 ≤ s.addend) "a bind has a tag or a negative addend"
    return [(24,s.value),(8,s.addend.toNat),(19,0)]
  | true, false, none => do
    require (s.addend = 0) "a rebase has an addend"
    return [(43,s.value),(8,s.high)]
  | true, true, none => do
    require (s.high = 0 && signedFits 19 s.addend) "a bind has a tag or a large addend"
    return [(24,s.value),(8,0),(19,twos 19 s.addend)]
  | true, false, some a => do
    require (s.addend = 0 && s.high = 0) "a signed pointer has an addend or a tag"
    return [(32,s.value),(16,a.diversity),(1,a.address.toNat),(2,a.key)]
  | true, true, some a => do
    require (s.addend = 0 && s.high = 0) "a signed pointer has an addend or a tag"
    return [(24,s.value),(8,0),(16,a.diversity),(1,a.address.toNat),(2,a.key)]
  | false, _, some _ => .error "only arm64e has signed pointers"

def encode (arm64e : Bool) (s : Slot) (next : Nat) : Result Nat := do
  let p ← payload arm64e s
  let whole := if arm64e then [(51,pack p),(11,next),(1,s.bind.toNat),(1,s.auth.isSome.toNat)]
    else [(51,pack p),(12,next),(1,s.bind.toNat)]
  require (fits p && fits whole) "a pointer does not fit its chain"
  return pack whole

def decodePlain (w : Nat) : Result (Slot × Nat) :=
  match unpack [51,12,1] w with
  | [p,next,0] => match unpack [36,8,7] p with
    | [t,high,_] => .ok (⟨false,t,high,0,none⟩,next)
    | _ => .error "bad pointer"
  | [p,next,_] => match unpack [24,8,19] p with
    | [n,a,_] => .ok (⟨true,n,0,a,none⟩,next)
    | _ => .error "bad pointer"
  | _ => .error "bad pointer"

def decodeArm64e (w : Nat) : Result (Slot × Nat) :=
  match unpack [51,11,1,1] w with
  | [p,next,0,0] => match unpack [43,8] p with
    | [t,high] => .ok (⟨false,t,high,0,none⟩,next)
    | _ => .error "bad pointer"
  | [p,next,_,0] => match unpack [24,8,19] p with
    | [n,_,a] => .ok (⟨true,n,0,untwos 19 a,none⟩,next)
    | _ => .error "bad pointer"
  | [p,next,0,_] => match unpack [32,16,1,2] p with
    | [t,d,a,k] => .ok (⟨false,t,0,0,some ⟨k,d,a = 1⟩⟩,next)
    | _ => .error "bad pointer"
  | [p,next,_,_] => match unpack [24,8,16,1,2] p with
    | [n,_,d,a,k] => .ok (⟨true,n,0,0,some ⟨k,d,a = 1⟩⟩,next)
    | _ => .error "bad pointer"
  | _ => .error "bad pointer"

/-- A word's contents and the distance to the next one, zero for the last. -/
def decode (arm64e : Bool) (w : Nat) : Result (Slot × Nat) :=
  if arm64e then decodeArm64e w else decodePlain w

/-! Imports -/

structure Import where
  origin : Origin
  name : String
  /-- Added to the pointer's own addend. -/
  addend : Int
  optional : Bool
  deriving DecidableEq, Repr, Inhabited

deriving instance Hashable for Origin
deriving instance Hashable for Import

/-- A library's number in `n` bits. The highest fifteen are special. -/
def ordinal (n : Nat) : Origin → Result Nat
  | .self => .ok 0
  | .main => .ok (2^n-1)
  | .flat => .ok (2^n-2)
  | .weak => .ok (2^n-3)
  | .library i => do
    require (i+1+15 < 2^n) "too many libraries"
    return i+1

def readOrdinal (n v : Nat) : Result Origin :=
  if v = 0 then .ok .self
  else if v = 2^n-1 then .ok .main
  else if v = 2^n-2 then .ok .flat
  else if v = 2^n-3 then .ok .weak
  else if v+15 < 2^n then .ok (.library (v-1))
  else .error s!"unknown special library {v}"

/-- Bytes in an import of formats DYLD_CHAINED_IMPORT, _ADDEND and _ADDEND64. -/
def importSize : Nat → Nat
  | 1 => 4
  | 2 => 8
  | _ => 16

def importFields (kind name : Nat) (i : Import) : Result (List (Nat × Nat)) :=
  let narrow := fun o => [(8,o),(1,i.optional.toNat),(23,name)]
  let wide := fun o => [(16,o),(1,i.optional.toNat),(15,0),(32,name)]
  match kind with
  | 1 => do
    let o ← ordinal 8 i.origin
    require (fits (narrow o) && i.addend = 0) "too many names, or an import has an addend"
    return [(4,pack (narrow o))]
  | 2 => do
    let o ← ordinal 8 i.origin
    require (fits (narrow o) && signedFits 32 i.addend) "too many names, or an import's addend is too large"
    return [(4,pack (narrow o)),(4,twos 32 i.addend)]
  | _ => do
    let o ← ordinal 16 i.origin
    require (fits (wide o) && signedFits 64 i.addend) "too many names, or an import's addend is too large"
    return [(8,pack (wide o)),(8,twos 64 i.addend)]

/-- The import at `p`, whose name is in the pool at `names`. -/
def readImport (b : ByteArray) (kind names p : Nat) : Result Import := do
  let whole := fun (bits o optional name : Nat) (addend : Int) => do
    let (l,_) ← readName b (names+name)
    return (⟨← readOrdinal bits o,spelled l,addend,optional = 1⟩ : Import)
  let narrow := fun (addend : Int) => do
    match unpack [8,1,23] (← field b p 4) with
    | [o,k,n] => whole 8 o k n addend
    | _ => .error "bad import"
  match kind with
  | 1 => narrow 0
  | 2 => narrow (untwos 32 (← field b (p+4) 4))
  | 3 => do
    match unpack [16,1,15,32] (← field b p 8) with
    | [o,k,_,n] => whole 16 o k n (untwos 64 (← field b (p+8) 8))
    | _ => .error "bad import"
  | k => .error s!"unknown import format {k}"

/-- Imports and the names they use, the first at `name` in the pool. -/
def importTable (kind : Nat) : Nat → List Import → Result (List UInt8 × List UInt8)
  | _, [] => .ok ([],[])
  | name, i :: r => do
    let here ← record (← importFields kind name i)
    let l ← nameBytes i.name
    let (rest,names) ← importTable kind (name+l.length+1) r
    return (here ++ rest,(l ++ [0]) ++ names)

def readImports (b : ByteArray) (kind names : Nat) : Nat → Nat → Result (List Import)
  | 0, _ => .ok []
  | n+1, p => do return (← readImport b kind names p) :: (← readImports b kind names n (p+importSize kind))

/-- The table in the smallest format that can hold it. -/
def importsIn (l : List Import) : Result (Nat × List UInt8 × List UInt8) :=
  match importTable 1 1 l with
  | .ok t => .ok (1,t)
  | .error _ => match importTable 2 1 l with
    | .ok t => .ok (2,t)
    | .error _ => do return (3,← importTable 3 1 l)

/-! Pointers -/

/-- Whether an addend can stay in the pointer. -/
def inline (arm64e : Bool) (auth : Option Auth) (addend : Int) : Bool :=
  if auth.isSome then addend = 0
  else if arm64e then signedFits 19 addend
  else 0 ≤ addend && addend < 256

/-- The import that a pointer needs. An addend that does not fit the
pointer goes there. -/
def wanted (arm64e : Bool) (p : Pointer) : Option Import :=
  match p.word with
  | .rebase _ => none
  | .bind origin name addend optional =>
    some ⟨origin,name,if inline arm64e p.auth addend then 0 else addend,optional⟩

/-- Every import once, in order of first use, and their numbers. -/
def number (l : List Import) : Array Import × Std.HashMap Import Nat :=
  l.foldl (fun (all,known) i =>
    if known.contains i then (all,known) else (all.push i,known.insert i all.size)) (#[],∅)

structure Imports where
  all : Array Import
  known : Std.HashMap Import Nat

def slotOf (f : Format) (imports : Imports) (p : Pointer) : Result Slot :=
  match p.word with
  | .rebase a => do return ⟨false,← offset f.origin a,p.high,0,p.auth⟩
  | .bind origin name addend optional => do
    let own := if inline f.arm64e p.auth addend then addend else 0
    let i : Import := ⟨origin,name,addend-own,optional⟩
    let n := imports.known.getD i 0
    require (imports.all[n]? = some i) s!"{name} is not imported"
    return ⟨true,n,p.high,own,p.auth⟩

/-- A pointer's place in the file and its word. -/
def place (f : Format) (imports : Imports) (s : Region) (p : Pointer) : Result (Nat × Slot) := do
  require (s.address ≤ p.address && p.address+8 ≤ s.address+min s.size s.stored)
    s!"the pointer at {p.address} is not stored in the file"
  require (!p.delayed) "a chain has no delayed pointers"
  return (s.offset+(p.address-s.address),← slotOf f imports p)

def unplace (f : Format) (imports : Array Import) (s : Region) : Nat × Slot → Result Pointer
  | (p,slot) => do
    let word ← if slot.bind then
        match imports[slot.value]? with
        | some i => .ok (.bind i.origin i.name (slot.addend+i.addend) i.optional)
        | none => .error s!"there is no import {slot.value}"
      else .ok (.rebase (f.origin+slot.value))
    return ⟨s.address+(p-s.offset),word,slot.auth,slot.high,false⟩

/-! Chains -/

/-- The distance from `p` to the next pointer. -/
def link (f : Format) (p : Nat) : List (Nat × Slot) → Result Nat
  | [] => .ok 0
  | (q,_) :: _ => do
    require (p < q && (q-p)%f.stride = 0) "pointers overlap or are not aligned"
    return (q-p)/f.stride

/-- The words of one page, which ends at `limit`. -/
def chain (f : Format) (limit : Nat) : List (Nat × Slot) → Result (List Write)
  | [] => .ok []
  | (p,s) :: r => do
    require (p+8 ≤ limit) "a pointer crosses a page"
    return ⟨p,le 8 (← encode f.arm64e s (← link f p r))⟩ :: (← chain f limit r)

def follow (b : ByteArray) (f : Format) (limit : Nat) : Nat → Nat → Result (List (Nat × Slot))
  | 0, _ => .error "a chain does not end"
  | fuel+1, p => do
    require (p+8 ≤ limit) "a chain leaves its page"
    let (s,next) ← decode f.arm64e (← field b p 8)
    if next = 0 then return [(p,s)] else return (p,s) :: (← follow b f limit fuel (p+next*f.stride))

/-- Divide pointers in order among pages of `size` bytes from `start`. -/
def paged (size : Nat) : Nat → Nat → List (Nat × Slot) → List (List (Nat × Slot))
  | 0, _, [] => []
  | 0, _, r => [r]
  | n+1, start, r =>
    let inside := fun (x : Nat × Slot) => decide (x.1 < start+size)
    r.takeWhile inside :: paged size n (start+size) (r.dropWhile inside)

/-- DYLD_CHAINED_PTR_START_NONE. -/
def noStart : Nat := 0xffff

def firstStart (start : Nat) : List (Nat × Slot) → Result Nat
  | [] => .ok noStart
  | (p,_) :: _ => do
    require (start ≤ p && p-start < 0x8000) "a pointer is before its page"
    return p-start

/-- Each page's first pointer, and all the words. -/
def pageStarts (f : Format) (size : Nat) : Nat → List (List (Nat × Slot)) → Result (List Nat × List Write)
  | _, [] => .ok ([],[])
  | start, g :: r => do
    let first ← firstStart start g
    let words ← chain f (start+size) g
    let (starts,rest) ← pageStarts f size (start+size) r
    return (first :: starts,words ++ rest)

def readStarts (b : ByteArray) (f : Format) (size : Nat) : Nat → List Nat → Result (List (Nat × Slot))
  | _, [] => .ok []
  | start, first :: r => do
    let here ← if first = noStart then .ok []
      else if first < 0x8000 then follow b f (start+size) size (start+first)
      else .error "a page has several chains"
    return here ++ (← readStarts b f size (start+size) r)

/-- dyld_chained_starts_in_segment, up to a multiple of eight bytes. -/
def segmentFields (image : Image) (s : Region) (starts : List Nat) : List (Nat × Nat) :=
  [(4,22+2*starts.length),(2,pageSize image),(2,(format image).code),(8,s.address-image.base),(4,0),
    (2,starts.length)] ++ starts.map (2,·)

/-- The table of each segment's position, the descriptions from `place`
on, and all the words. -/
def segments (image : Image) (imports : Imports) : Nat → List Region → List Pointer →
    Result (List Nat × List UInt8 × List Write)
  | _, [], [] => .ok ([],[],[])
  | _, [], p :: _ => .error s!"the pointer at {p.address} is outside every segment, or out of order"
  | at_, s :: r, pointers => do
    let inside := fun (p : Pointer) => decide (p.address < s.address+s.size)
    let here := pointers.takeWhile inside
    let later := pointers.dropWhile inside
    if here = [] then
      let (table,infos,words) ← segments image imports at_ r later
      return (0 :: table,infos,words)
    else do
      let slots ← here.mapM (place (format image) imports s)
      let last := (slots.getLast?.map (·.1)).getD 0
      let pages := (last-s.offset)/pageSize image+1
      let (starts,words) ← pageStarts (format image) (pageSize image) s.offset
        (paged (pageSize image) pages s.offset slots)
      let _ ← offset image.base s.address
      let info ← record (segmentFields image s starts)
      let info := info ++ List.replicate ((8-info.length%8)%8) 0
      let (table,infos,rest) ← segments image imports (at_+info.length) r later
      return (at_ :: table,info ++ infos,words ++ rest)

def readSegment (image : Image) (imports : Array Import) (b file : ByteArray) (s : Region) (p : Nat) :
    Result (List Pointer) := do
  let size ← field b (p+4) 2
  let f ← knownFormat image (← field b (p+6) 2)
  require (image.base+(← field b (p+8) 8) = s.address) "a segment's chains start at another address"
  let starts ← readMany b 2 (← field b (p+20) 2) (p+22)
  (← readStarts file f size s.offset starts).mapM (unplace f imports s)

/-- `p` is a position in the table that starts at `starts`. -/
def readSegments (image : Image) (imports : Array Import) (b file : ByteArray) (starts : Nat) :
    Nat → List Region → Result (List Pointer)
  | _, [] => .ok []
  | p, s :: r => do
    let at_ ← field b p 4
    let here ← if at_ = 0 then .ok [] else readSegment image imports b file s (starts+at_)
    return here ++ (← readSegments image imports b file starts (p+4) r)

end Chain
open Chain

/-- The table for pointers in order of address, and the words to store. -/
def writeFixups (image : Image) (pointers : List Pointer) : Result (List UInt8 × List Write) := do
  let (all,known) := number (pointers.filterMap (wanted (format image).arm64e))
  let (kind,imports,names) ← importsIn all.toList
  let count := image.segments.length
  let (table,infos,words) ← segments image ⟨all,known⟩ (8*((4+4*count+7)/8)) image.segments pointers
  let table ← record ((4,count) :: table.map (4,·))
  let table := table ++ List.replicate (8*((4+4*count+7)/8)-table.length) 0
  let importsAt := 32+table.length+infos.length
  let head ← record [(4,0),(4,32),(4,importsAt),(4,importsAt+imports.length),(4,all.size),(4,kind),(4,0),(4,0)]
  return (head ++ (table ++ (infos ++ (imports ++ (0 :: names)))),words)

/-- The pointers that dyld fills in, from the table `b` and the whole `file`. -/
def readFixups (image : Image) (b file : ByteArray) : Result (List Pointer) := do
  require ((← field b 0 4) = 0 && (← field b 24 4) = 0) "unknown version of chained fixups"
  let starts ← field b 4 4
  let kind ← field b 20 4
  let imports ← readImports b kind (← field b 12 4) (← field b 16 4) (← field b 8 4)
  require ((← field b starts 4) = image.segments.length) "the chains describe another number of segments"
  readSegments image imports.toArray b file starts (starts+4) image.segments

end MachoLink.Tables
