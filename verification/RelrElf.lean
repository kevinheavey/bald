import RelrMixed
import RelrMapping
import RelrStore
import RelrDecisions

/-!
Executable, fail-closed reader for the relative-only x86 PIE fixtures.
The checker takes the bytes of a linked ELF and a source manifest.
It never uses section names, section headers or the linker's parser.
Program headers map the dynamic directory, relocation tables and fields.
-/
namespace Relr.Elf

open Mapping Mixed

def bytes (b : ByteArray) (p : Nat) : Nat :=
  if h : p < b.size then (b.get ⟨p, h⟩).toNat else 0

def number (b : ByteArray) (p n : Nat) : Nat := value (Store.read (bytes b) p n)

structure Table where
  address : Nat
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

structure Parsed where
  width : Nat
  segments : List Segment
  dynamic : Segment
  relr : Option Table
  other : Option Table
  ops : List Action

def word (b : ByteArray) (w : Nat) (ss : List Segment) (p : Nat) : Option Nat :=
  (mapRange ss b.size p w).map fun o => number b o w

def field (b : ByteArray) (e : Parsed) := word b e.width e.segments

abbrev Tags := List (Nat × Nat)

def need (condition : Bool) (why : String) : Except String Unit :=
  if condition then .ok () else .error why

def header (b : ByteArray) (w p : Nat) : Segment :=
  let u := number b
  let start := p + w
  let len := start + 3*w
  ⟨u p 4, u start w, u (start+w) w, u len w, u (len+w) w⟩

def tags (b : ByteArray) (w : Nat) (s : Segment) : Except String Tags := do
  need (s.filesz % (2*w) == 0 && s.offset + s.filesz ≤ b.size) "truncated PT_DYNAMIC"
  let mut result := []
  for i in [:s.filesz / (2*w)] do
    let off := s.offset + 2*w*i
    let key := number b off w
    if key == 0 then return result.reverse
    need (!result.any (fun t : Nat × Nat => t.1 == key)) "duplicate dynamic tag"
    result := (key, number b (off+w) w) :: result
  throw "unterminated PT_DYNAMIC"

def table (b : ByteArray) (ss : List Segment) (ts : Tags)
    (address size stride unit : Nat) : Except String (Option Table) := do
  match ts.lookup address, ts.lookup size, ts.lookup stride with
  | none, none, none => return none
  | some p, some n, some k =>
    need (k == unit && n % unit == 0) "bad dynamic entry size or length"
    let some off := mapRange ss b.size p n | throw "unmapped dynamic table"
    return some ⟨p, off, n⟩
  | _, _, _ => throw "incomplete dynamic table tags"

def payload (b : ByteArray) (t : Option Table) :=
  match t with
  | none => []
  | some a => Store.read (bytes b) a.offset a.size

def unpacked (b : ByteArray) (w : Nat) (t : Table) : Except String (List Action) := do
  let stride := if w == 4 then 8 else 24
  let mut ops := []
  for i in [:t.size / stride] do
    let p := t.offset + i*stride
    -- R_386_RELATIVE and R_X86_64_RELATIVE are both 8 with symbol zero.
    need (number b (p+w) w == 8) "unsupported residual relocation"
    let v := if w == 4 then none else some (number b (p+2*w) w)
    ops := Action.mk (number b p w) v :: ops
  return ops.reverse

def directory (b : ByteArray) : Except String (Nat × List Segment × Segment × Tags) := do
  let u := number b
  need (b.size ≥ 52 && u 0 4 == 0x464c457f && u 5 2 == 0x0101) "bad ELF identification"
  let w := if u 4 1 == 1 then 4 else 8
  let small := w == 4
  let eh := if small then 52 else 64
  let ph := if small then 32 else 56
  need (u 4 1 == w/4 && u 16 2 == 3 && u 18 2 == (if small then 3 else 62) &&
    u 20 4 == 1 && b.size ≥ eh && u (eh-12) 2 == eh) "expected i386 or x86-64 ET_DYN"
  let start := u (24+w) w
  let count := u (eh-8) 2
  need (u (eh-10) 2 == ph && start ≥ eh && count < 65535 &&
    start + count*ph ≤ b.size) "bad program headers"
  let ss := (List.range count).map fun i => header b w (start+i*ph)
  need (layoutOk ss b.size) "invalid or overlapping load segments"
  let [dyn] := ss.filter (fun s => s.kind == 2) | throw "expected one PT_DYNAMIC"
  need (mapRange ss b.size dyn.vaddr dyn.filesz == some dyn.offset) "PT_DYNAMIC mapping"
  let ts ← tags b w dyn
  return (w, ss, dyn, ts)

def parse (b : ByteArray) : Except String Parsed := do
  let (w, ss, dyn, ts) ← directory b
  let small := w == 4
  let packed ← table b ss ts 36 35 37 w
  let other ← if small then table b ss ts 17 18 19 8 else table b ss ts 7 8 9 24
  -- Keep this format small. In particular no PLT, Android packed
  -- format, dependency or second relocation mechanism may be ignored.
  let allowed := [4,5,6,10,11,21,30,35,36,37,0x6ffffef5,0x6ffffffb] ++
    (if small then [17,18,19,0x6ffffffa] else [7,8,9,0x6ffffff9])
  need (ts.all (fun t => allowed.contains t.1)) "outside relative-only ELF subset"
  let tail ← match other with
    | none => pure []
    | some t => unpacked b w t
  let relativeCount := (ts.lookup (if small then 0x6ffffffa else 0x6ffffff9)).getD 0
  need (relativeCount ≤ tail.length) "relative count exceeds table"
  let front := (readWire w false (payload b packed)).map (fun p => Action.mk p none)
  return ⟨w, ss, dyn, packed, other, front ++ tail⟩

/-- The original manifest distinguishes a REL slot from a RELR slot.
Both use implicit addends on i386. The RELR list is checked separately. -/
def normalize (w : Nat) (fs : List Field) : List Field :=
  fs.map fun f => if w == 4 && f.kind == .explicit then { f with kind := .implicit } else f

def packedSites (fs : List Field) : List Nat :=
  (fs.filter (fun f => f.kind == .implicit)).map Field.site

def canonicalWire (w : Nat) (fs : List Field) (n : Nat) : List Nat :=
  let data := Refinement.production w (packedSites fs)
  serialize w false (data ++ List.replicate (n / w - data.length) 1)

def away (o n : Nat) (t : Option Table) : Bool :=
  match t with
  | none => true
  | some a => decide (o + n ≤ a.offset ∨ a.offset + a.size ≤ o)

def clear (b : ByteArray) (e : Parsed) (f : Field) : Bool :=
  match mapRange e.segments b.size f.site e.width with
  | none => false
  | some o => away o e.width e.relr && away o e.width e.other &&
    decide (o + e.width ≤ e.dynamic.offset ∨ e.dynamic.offset + e.dynamic.filesz ≤ o)

def certify (b : ByteArray) (e : Parsed) (fs : List Field) (present strict : Bool) : Bool :=
  let wire := payload b e.relr
  let sites := packedSites fs
  (e.width == 4 || e.width == 8) && layoutOk e.segments b.size &&
    e.relr.isSome == present && readWire e.width false wire == sites &&
    (!strict || (wire == canonicalWire e.width fs wire.length &&
      (e.width != 8 || readIncremental wire == some sites))) &&
    fs.all (clear b e) && Mixed.check e.width (field b e) (normalize e.width fs) e.ops

end Relr.Elf
