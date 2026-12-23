import MachoLinkInputs
import MachoLinkReloc
import CoreLinkLive

/-! The pieces that reach the output. A piece is an atom of an object or a
common symbol. The core marks what is needed. This module says what each
piece needs. -/
namespace MachoLink
open CoreLink
open Std

structure Piece where
  /-- A position in `Resolved.files`. Not for common symbols. -/
  file : Option Nat
  section_ : Nat
  /-- As in the object. -/
  segment : String
  name : String
  flags : Nat
  align : Nat
  /-- In the section and in the object's address space. -/
  start : Nat
  address : Nat
  size : Nat
  /-- Empty if the piece is all zeros. -/
  data : ByteArray
  fixups : Array Fixup
  symbols : Array Nat
  deriving Inhabited

/-- What `__compact_unwind` says about one function. -/
structure Function where
  file : Nat
  /-- The function's piece, and where it starts in it. -/
  piece : Nat
  offset : Nat
  length : Nat
  /-- Without the bits that the output's table sets by itself. -/
  encoding : Nat
  personality : Option Referent
  lsda : Option (Nat × Nat)
  /-- The piece with its record in `__eh_frame`, and the unwind program there. -/
  frame : Option (Nat × ByteArray) := none
  deriving Inhabited, DecidableEq

structure Pieces where
  all : Array Piece := #[]
  /-- For each section of each file, its first piece. -/
  first : Array (Array (Option Nat)) := #[]
  atoms : Array (Array (Array Atom)) := #[]
  commons : HashMap String Nat := {}
  functions : Array Function := #[]
  deriving Inhabited

/-- Unwind records are never needed for themselves, only by their functions. -/
def Piece.frames (p : Piece) : Bool := p.segment == "__TEXT" && p.name == "__eh_frame"

def Section.type (s : Section) : Nat := s.flags%256

def isUnwind (s : Section) : Bool := s.segment == "__LD" && s.name == "__compact_unwind"

/-- Sections that say something to linkers and debuggers. S_ATTR_DEBUG marks the last. -/
def Section.dropped (s : Section) : Bool :=
  s.flags &&& 0x2000000 != 0 || ["__DWARF","__LD","__LLVM"].contains s.segment

/-- S_REGULAR, S_ZEROFILL, literals, pointers to initializers, S_COALESCED,
S_INTERPOSING and the thread-local kinds. -/
def known : List Nat := [0,1,2,3,4,5,6,9,0xa,0xb,0xd,0xe,0x11,0x12,0x13,0x15]

/-- Reject what only later streams of the roadmap implement. -/
def ObjectFile.supported (f : ObjectFile) : Result Unit := label f.path do
  for s in f.sections do
    if s.dropped then continue
    let name := s!"{s.segment},{s.name}"
    require (known.contains s.type) s!"{name}: unsupported section type {s.type}"
  for s in f.symbols do
    require (!s.resolver) s!"{s.name}: symbol resolvers are unsupported"
    if let .alias target := s.location then throw s!"{s.name}: an alias of {target} is unsupported"

namespace Pieces

/-- The piece at an address of an object's section, and the offset in it. -/
def locate (x : Pieces) (r : Resolved) (file section_ address : Nat) : Option (Nat × Nat) := do
  let s ← ((← r.files[file]?).sections)[section_]?
  let first ← ((← x.first[file]?)[section_]?).join
  if address < s.address then none
  let atoms ← (← x.atoms[file]?)[section_]?
  let k ← Read.atomAt atoms (address-s.address)
  let a ← atoms[k]?
  return (first+k,address-s.address-a.start)

/-- Where a home is, if it is in some piece. -/
def of (x : Pieces) (r : Resolved) : Home → Option (Nat × Nat)
  | .inside f s a => x.locate r f s a
  | .common name => (x.commons[name]?).map (·,0)
  | _ => none

/-- The function, personality and exception table of a record. -/
private def readFunction (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (a : Atom) (data : ByteArray) :
    Result (Option Function) := do
  let at_ := fun (offset : Nat) => a.fixups.find? (·.offset == offset)
  -- The record belongs to this file's own function, even if another file's one is chosen.
  let place := fun (q : Fixup) => do
    require (q.kind.code == 0 && q.kind.minus.isNone) "an unwind record has a relocation that is not a pointer"
    let value := ((← field data (a.start+q.offset) 8) : Int)+q.addend
    match q.target with
    | .section_ k => return x.locate r file k value.toNat
    | .symbol i => match f.symbols[i]!.location with
      | .inside k => return x.locate r file k (value+f.symbols[i]!.value).toNat
      | _ => throw "an unwind record is about a symbol of another file"
  let some function := at_ 0 | throw "an unwind record names no function"
  let some (piece,offset) ← place function | return none
  let encoding ← field data (a.start+12) 4
  let personality ← match at_ 16 with
    | none =>
      require ((← field data (a.start+16) 8) == 0) "a personality function has no symbol"
      pure none
    | some q => match q.target with
      | .symbol i =>
        require (q.addend == 0 && (← field data (a.start+16) 8) == 0) "a personality function has an addend"
        pure (some (r.referent file i))
      | .section_ k => throw s!"a personality function in section {k} has no symbol"
  let lsda ← match at_ 24 with
    | none => pure none
    | some q => do
      let some p ← place q | throw "an exception table is not in the output"
      pure (some p)
  return some ⟨file,piece,offset,← field data (a.start+8) 4,encoding%2^28,personality,lsda,none⟩

/-- The compact encoding that defers to `__eh_frame`. The low 24 bits say where. -/
def dwarf : Nat := 3*2^24

/-- Use the records in `__eh_frame` for the functions of a file that have no
compact encoding, or one that asks for such a record. -/
private def addFrames (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) : Result Pieces := do
  let mut out := x.functions
  let mut index := HashMap.ofList ((out.toList.zipIdx.filter (·.1.file == file)).map fun (g,i) => ((g.piece,g.offset),i))
  let place := fun (a : Nat) => do return x.locate r file (← Dwarf.sectionAt f a) a
  for (k,a,g) in ← f.frames do
    let (some (piece,offset),some (record,_)) := (← place g.start,x.locate r file k a) | continue
    let lsda ← match g.lsda with
      | none => pure none
      | some l => do
        let some p ← place l | throw "an exception table is not in the output"
        pure (some p)
    let new : Function := ⟨file,piece,offset,g.stop-g.start,dwarf,g.personality.map (r.referent file),lsda,some (record,g.program)⟩
    match index[(piece,offset)]? with
    | none =>
      index := index.insert (piece,offset) out.size
      out := out.push new
    | some i => if out[i]!.encoding/2^24 == 3 && out[i]!.frame.isNone then out := out.set! i new
  for g in out do
    require (g.file != file || g.encoding/2^24 != 3 || g.frame.isSome) "a function without its record in __eh_frame"
  return { x with functions := out }

def make (r : Resolved) : Result Pieces := do
  let mut x : Pieces := {}
  for file in [0:r.files.size] do
    let f := r.files[file]!
    f.supported
    let atoms ← f.divide
    let mut all := x.all
    let mut first := #[]
    for k in [0:f.sections.size] do
      let s := f.sections[k]!
      -- The image has one record about compilers, in the file that the linker made.
      if s.dropped || isInfo s && r.made != some file then first := first.push none; continue
      first := first.push (some all.size)
      for a in atoms[k]! do
        let data := if Read.zeroFilled s.flags then .empty else s.data.extract a.start (a.start+a.size)
        -- Clang can leave the descriptors of thread-local variables unaligned, but they hold pointers.
        let align := if s.type == 0x13 then max s.align 8 else if Read.isFrames s then 4 else s.align
        -- Unwinders stop at a gap between two records, so there must be none.
        require (!Read.isFrames s || (a.start%4 == 0 && a.size%4 == 0)) s!"{f.path}: unaligned unwind records"
        all := all.push ⟨some file,k,s.segment,s.name,s.flags,align,a.start,s.address+a.start,a.size,data,a.fixups,a.symbols⟩
    x := { x with all, first := x.first.push first, atoms := x.atoms.push atoms }
  for g in r.table.globals do
    if let some (size,align) := g.chosen.bind (·.claim.common) then
      x := { x with commons := x.commons.insert g.name x.all.size
                    all := x.all.push ⟨none,0,"__DATA","__common",1,align,0,0,size,.empty,#[],#[]⟩ }
  for file in [0:r.files.size] do
    let f := r.files[file]!
    for k in [0:f.sections.size] do
      let s := f.sections[k]!
      if isUnwind s then
        for a in x.atoms[file]![k]! do
          if a.size == 0 then continue
          if let some y ← label f.path (readFunction x r file f a s.data) then
            x := { x with functions := x.functions.push y }
    if f.sections.any (·.frames) then x ← label f.path (addFrames x r file f)
  return x

end Pieces

/-! ### What a fixup refers to -/

/-- The ends of a fixup's formula. A number with a symbol counts from the
symbol, and one with a section is an address in the object. -/
def ends (f : ObjectFile) (q : Fixup) (stored : Nat) : List (Target × Int) :=
  let form : Reloc.Form := if q.kind.code == 0 then .number q.kind.width else .branch
  let addend := Reloc.implicit f.arch q.kind.code form stored+q.addend
  match q.kind.minus with
  | none => [(q.target,addend)]
  | some (.symbol i) => [(q.target,addend),(.symbol i,0)]
  | some (.section_ k) =>
    let start : Int := ((f.sections[k]?).map (·.address)).getD 0
    [(q.target,addend+start),(.section_ k,start)]

/-- Strings are pieces of their own, so an offset from the name of one can
lead into another. -/
def isStrings (s : Section) : Bool := s.type == 2

/-- The piece that one end leads to, if it is in this image. -/
def Pieces.reach (x : Pieces) (r : Resolved) (file : Nat) : Target × Int → Option (Nat × Nat)
  | (.section_ k,address) => if address < 0 then none else x.locate r file k address.toNat
  | (.symbol i,addend) =>
    match r.home (r.referent file i) with
    | .inside f k a =>
      if ((r.files[f]?).bind (·.sections[k]?)).any isStrings && 0 ≤ (a : Int)+addend then
        (x.locate r f k ((a : Int)+addend).toNat).or (x.locate r f k a)
      else x.locate r f k a
    | h => x.of r h

namespace Job

/-- Whether other images can find a name that this one defines. -/
def visible (j : Job) (name : String) : Bool :=
  match j.resolved.chosen name with
  | none => false
  | some c =>
    let o := j.options
    let any := fun (ps : List String) => ps.any (Options.matches_ · name)
    !c.claim.hidden && (if o.exported.isEmpty && o.exportedFiles.isEmpty then !any o.unexported else any o.exported)

/-- Whether dyld may replace the definition by another image's. -/
def shared (j : Job) (name : String) : Bool := (j.resolved.chosen name).any (·.claim.weak) && j.visible name

/-- A piece whose global names were all defined elsewhere. -/
def lost (j : Job) (p : Piece) : Bool :=
  match p.file with
  | none => false
  | some file =>
    let names := p.symbols.toList.filterMap fun i => (j.resolved.files[file]!.symbols[i]?).filter (·.claim.isSome) |>.map (i,·)
    !names.isEmpty && names.all fun (i,s) => (j.resolved.chosen s.name).any fun c => c.file != file || c.symbol != i

/-- REFERENCED_DYNAMICALLY, or `.no_dead_strip`. -/
private def pinned (s : Symbol) : Bool := s.kept || s.desc &&& 0x10 != 0

/-- Whether a piece stays although nothing refers to it. -/
def root (j : Job) (p : Piece) : Bool :=
  if j.lost p || p.frames then false
  else if !j.options.collect then true
  else
    let type := p.flags%256
    let keep := j.options.kind != .program || j.options.offering || !j.options.exported.isEmpty
    [9,0xa,0xd,0x15].contains type || p.flags &&& 0x10000000 != 0 ||
      match p.file with
      | none => false
      | some file =>
        let f := j.resolved.files[file]!
        !f.atoms || p.symbols.any fun i => (f.symbols[i]?).any fun s => pinned s || keep && s.external && j.visible s.name

/-- The pieces that define the names which the command line asks for. -/
def asked (j : Job) (x : Pieces) : List Nat :=
  (roots j.options).filterMap fun name => (x.of j.resolved (j.resolved.home (.global name))).map (·.1)

/-- The pieces that each one's fixups lead to. -/
def targets (j : Job) (x : Pieces) (p : Piece) : List Nat :=
  match p.file with
  | none => []
  | some file => p.fixups.toList.flatMap fun q =>
    (ends j.resolved.files[file]! q ((field p.data q.offset q.kind.width).toOption.getD 0)).filterMap fun e =>
      (x.reach j.resolved file e).map (·.1)

/-- What each piece needs. A function needs its personality, exception table
and unwind record. S_ATTR_LIVE_SUPPORT turns the arrow round: whatever such a piece
refers to needs the piece. -/
def edges (j : Job) (x : Pieces) : Array (List Nat) := Id.run do
  let mut out := x.all.map (j.targets x)
  for i in [0:x.all.size] do
    if x.all[i]!.flags &&& 0x8000000 != 0 && !x.all[i]!.frames then
      for t in out[i]! do out := out.modify t (i :: ·)
  for f in x.functions do
    let more := (f.personality.bind fun p => x.of j.resolved (j.resolved.home p)).toList ++ f.lsda.toList
    out := out.modify f.piece (more.map (·.1) ++ (f.frame.map (·.1)).toList ++ ·)
  return out

def starts (j : Job) (x : Pieces) : List Nat :=
  j.asked x ++ (List.range x.all.size).filter fun i => j.root x.all[i]!

def live (j : Job) (x : Pieces) : Vector Bool x.all.size :=
  let edges := j.edges x
  Live.needed x.all.size (edges.getD · []) (j.starts x)

/-- Exactly the pieces that something needs stay. -/
theorem live_exact {j : Job} {x : Pieces} {i : Nat} (lt : i < x.all.size) :
    (j.live x)[i] = true ↔ Live.Needed x.all.size ((j.edges x).getD · []) (j.starts x) i := Live.needed_exact lt

end Job
end MachoLink
