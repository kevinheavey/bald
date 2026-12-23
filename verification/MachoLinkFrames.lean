import MachoLinkRead
import MachoLinkRuntimeFrames
import CoreLinkPatch

/-! DWARF unwind records in objects. A function has one if the compact
encodings cannot describe it. Its addresses count from their own fields, and
assemblers leave out the relocations for them or name symbols that other files
can replace. `ObjectFile.settle` gives each such field a relocation to this
file's own function, so that records are data like any other from then on. -/
namespace MachoLink
open CoreLink
open MachoLink.Runtime (Table)

namespace Dwarf
open MachoLink.Runtime.Frames (Frame Record leb width common)
open Relr.Elf (number)

/-- ARM64_RELOC_POINTER_TO_GOT and X86_64_RELOC_GOT, which personality functions have. -/
def gotCode (arch : Arch) : Nat := if arch == .x64 then 4 else 7

private def symbolAddress (f : ObjectFile) (i : Nat) : Result Int :=
  match f.symbols[i]? with
  | some s => match s.location with
    | .inside _ => .ok s.value
    | _ => .error s!"an unwind record is about {s.name}, which is in another file"
  | none => .error "an unwind record names no symbol"

/-- The difference that a field stands for in the object's own address space. -/
def difference (f : ObjectFile) (q : Fixup) (minus : Target) (stored : Nat) : Result Int := do
  let addend := (BitVec.ofNat (8*q.kind.width) stored).toInt+q.addend
  let start := fun (k : Nat) => (((f.sections[k]?).map (·.address)).getD 0 : Int)
  let (base,from_) ← match minus with
    | .symbol i => pure ((0 : Int),← symbolAddress f i)
    | .section_ k => pure (start k,start k)
  match q.target with
  | .symbol i => return (← symbolAddress f i)+addend+base-from_
  | .section_ _ => return addend+base-from_

/-- The records with their differences filled in, and the other fixups. -/
def fill (f : ObjectFile) (s : Section) : Result (ByteArray × Array Fixup) :=
  s.fixups.foldlM (init := (s.data,#[])) fun (b,rest) q => do
    match q.kind.minus with
    | some m =>
      require (q.kind.code == 0) "unsupported relocation in an unwind record"
      let v ← difference f q m (← field b q.offset q.kind.width)
      return (← Patch.put b q.offset (le q.kind.width (Patch.word q.kind.width v)),rest)
    | none =>
      require (q.kind.code == gotCode f.arch && q.target matches .symbol _) "unsupported relocation in an unwind record"
      return (b,rest.push q)

/-- The records of a section without other relocations than those of the
personality functions, which become numbers of symbols. -/
def read (f : ObjectFile) (s : Section) (data : ByteArray) (personalities : Array Fixup) : Result (List Record) := do
  let b ← personalities.foldlM (init := data) fun b q => do
    let .symbol i := q.target | return b
    Patch.put b q.offset (le q.kind.width (Patch.word q.kind.width ((i : Int)-(s.address+q.offset : Nat))))
  let records ← Runtime.Frames.read b ⟨0,s.address,s.size⟩
  for r in records do
    if let some i := r.frame.bind (·.personality) then
      require (i < f.symbols.size) "a personality function has no symbol"
  return records

/-- The section that holds an address of the object. -/
def sectionAt (f : ObjectFile) (address : Nat) : Result Nat :=
  match f.sections.findIdx? fun s => s.address ≤ address && address < s.address+s.size with
  | some k => .ok k
  | none => .error s!"an unwind record refers to {address}, which is in no section"

/-- A field that holds the distance to `target` from the address `origin`. -/
structure Distance where
  offset : Nat
  width : Nat
  target : Nat
  origin : Nat

/-- The distances in the record of a function: its first record, which counts
backwards, its start, and its exception table. -/
def distances (b : ByteArray) (address size offset : Nat) (g : Frame) : Result (List Distance) := do
  let start := offset+4-number b (offset+4) 4
  let stop := offset+4+number b offset 4
  let c ← common b ⟨0,address,size⟩ (start+8) (start+4+number b start 4)
  require (c.pointer/16 == 1) "unsupported pointers in an unwind record"
  let n ← width (c.pointer%16)
  let here := fun offset width target => (⟨offset,width,target,address+offset⟩ : Distance)
  let always := [⟨offset+4,4,address+offset+4,address+start⟩,here (offset+8) n g.start]
  let some lsda := g.lsda | return always
  require (c.lsda/16 == 1) "unsupported pointers in an unwind record"
  let (_,p) ← leb b stop (offset+8+2*n)
  return always ++ [here p (← width (c.lsda%16)) lsda]

/-- Give each distance a relocation, with a nameless symbol where it counts from. -/
def explicit (f : ObjectFile) (k : Nat) : Result ObjectFile := do
  let s := f.sections[k]!
  let (data,personalities) ← fill f s
  let mut symbols := f.symbols
  let mut fixups := personalities
  for r in ← read f s data personalities do
    let some g := r.frame | continue
    for d in ← distances data s.address s.size r.offset g do
      let stored := (BitVec.ofNat (8*d.width) (← field data d.offset d.width)).toInt
      fixups := fixups.push
        { offset := d.offset, kind := ⟨0,d.width,false,some (.symbol symbols.size)⟩
          target := .section_ (← sectionAt f d.target), addend := d.target-stored }
      symbols := symbols.push
        { name := "", location := .inside k, value := d.origin, external := false, hidden := false, desc := 0 }
  return { f with symbols, sections := f.sections.set! k { s with data, fixups } }

end Dwarf

/-- Whether a section has unwind records. -/
def Section.frames (s : Section) : Bool := Read.isFrames s && s.size != 0

def ObjectFile.settle (f : ObjectFile) : Result ObjectFile := label f.path do
  (List.range f.sections.size).foldlM (init := f) fun g k =>
    if (g.sections[k]!).frames then label "__TEXT,__eh_frame" (Dwarf.explicit g k) else return g

/-- The unwind records of a settled object: the section and the address of each,
and what it says. Its personality is the number of a symbol. -/
def ObjectFile.frames (f : ObjectFile) : Result (List (Nat × Nat × Runtime.Frames.Frame)) := do
  let mut out := []
  for k in [0:f.sections.size] do
    let s := f.sections[k]!
    if !s.frames then continue
    for r in ← Dwarf.read f s s.data (s.fixups.filter (·.kind.minus.isNone)) do
      if let some g := r.frame then out := (k,s.address+r.offset,g) :: out
  return out.reverse

end MachoLink
