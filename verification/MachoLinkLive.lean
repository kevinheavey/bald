import MachoLinkFrames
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

/-- What `__compact_unwind` or `__eh_frame` says about one function. -/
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
  /-- For a function with a record in `__eh_frame`, the record's piece and its unwind program. -/
  frame : Option (Nat × ByteArray) := none
  deriving Inhabited, DecidableEq

/-- The compact mode that sends the unwinder to `__eh_frame`. -/
def dwarfMode (arch : Arch) : Nat := if arch == .x64 then 4 else 3

def Piece.isFrame (p : Piece) : Bool := p.segment == "__TEXT" && p.name == "__eh_frame"

structure Pieces where
  all : Array Piece := #[]
  /-- For each section of each file, its first piece. -/
  first : Array (Array (Option Nat)) := #[]
  atoms : Array (Array (Array Atom)) := #[]
  commons : HashMap String Nat := {}
  functions : Array Function := #[]
  deriving Inhabited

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
    if let .alias target := s.location then require (!s.weak) s!"{s.name}: a weak alias of {target} is unsupported"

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

/-- The same from a record in `__eh_frame`. -/
def readFrame (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (y : FrameRecord) : Result Function := do
  let place := fun (symbol : Nat) => x.of r (Resolved.symbolHome file f.symbols[symbol]!)
  let some (piece,offset) := place y.function | throw s!"the function of the unwind record at {y.start} is not in the output"
  let some (record,0) := x.locate r file y.section_ (f.sections[y.section_]!.address+y.start)
    | throw s!"the unwind record at {y.start} is not in the output"
  let lsda ← match y.lsda with
    | none => pure none
    | some symbol => do
      let some p := place symbol | throw "an exception table is not in the output"
      pure (some p)
  return ⟨file,piece,offset,y.length,dwarfMode f.arch*2^24,y.personality.map (r.referent file),lsda,some (record,y.program)⟩

/-- The function, personality and exception table of a record. -/
def readFunction (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (a : Atom) (data : ByteArray) :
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

/-- One record for each function. The compact one is enough if it says how to unwind. -/
def combine (arch : Arch) (compact frames : Array Function) : Result (Array Function) := do
  let place := fun (f : Function) => (f.piece,f.offset)
  let framed := frames.foldl (fun (s : HashSet (Nat × Nat)) f => s.insert (place f)) {}
  let mut done : HashSet (Nat × Nat) := {}
  let mut out := #[]
  for f in compact do
    if f.encoding/2^24 == dwarfMode arch then
      require (framed.contains (place f)) "a function has no record in __eh_frame, but its compact one refers to it"
    else if f.encoding != 0 || !framed.contains (place f) then
      out := out.push f
      done := done.insert (place f)
  return out ++ frames.filter fun f => !done.contains (place f)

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
        -- A gap between unwind records would end them.
        let align := if s.type == 0x13 then max s.align 8 else if Read.isFrames s then 1 else s.align
        all := all.push ⟨some file,k,s.segment,s.name,s.flags,align,a.start,s.address+a.start,a.size,data,a.fixups,a.symbols⟩
    x := { x with all, first := x.first.push first, atoms := x.atoms.push atoms }
  for g in r.table.globals do
    if let some (size,align) := g.chosen.bind (·.claim.common) then
      x := { x with commons := x.commons.insert g.name x.all.size
                    all := x.all.push ⟨none,0,"__DATA","__common",1,align,0,0,size,.empty,#[],#[]⟩ }
  for file in [0:r.files.size] do
    let f := r.files[file]!
    let mut compact := #[]
    for k in [0:f.sections.size] do
      let s := f.sections[k]!
      if isUnwind s then
        for a in x.atoms[file]![k]! do
          if a.size == 0 then continue
          if let some y ← label f.path (readFunction x r file f a s.data) then compact := compact.push y
    let frames ← label f.path (f.frames.mapM (readFrame x r file f))
    x := { x with functions := x.functions ++ (← label f.path (combine f.arch compact frames)) }
  return x

end Pieces

/-! ### What a fixup refers to -/

/-- The ends of a fixup's formula. A number with a symbol counts from the
symbol, and one with a section is an address in the object, or for an x86-64
instruction at `source` the distance to one. -/
def ends (f : ObjectFile) (q : Fixup) (source stored : Nat) : List (Target × Int) :=
  let form := ((Reloc.rule f.arch q.kind).map (·.form)).getD (.number q.kind.width)
  let addend := Reloc.implicit f.arch q.kind.code form stored+q.addend
  match q.kind.minus with
  | none => match q.target, form with
    | .section_ k, .relative _ => [(.section_ k,addend+source+4)]
    | t, _ => [(t,addend)]
  | some (.symbol i) => [(q.target,addend),(.symbol i,0)]
  | some (.section_ k) =>
    let start : Int := ((f.sections[k]?).map (·.address)).getD 0
    [(q.target,addend+start),(.section_ k,start)]

def isStrings (s : Section) : Bool := s.type == 2

/-- The string that a symbol is in, and where an offset from it leads: `none` if no string of the section is there. The end of the string itself
is in that string. This is only about a symbol that no other file's definition can replace. -/
def Pieces.string (x : Pieces) (r : Resolved) (file i : Nat) (addend : Int) : Option (Nat × Option (Nat × Nat)) := do
  let f ← r.files[file]?
  let s ← f.symbols[i]?
  let .inside k := s.location | none
  if !isStrings (← f.sections[k]?) || s.external && (f.arch == .x64 || s.desc &&& 0x80 != 0) then none
  let own ← x.locate r file k s.value
  let to := (own.2 : Int)+addend
  if addend == 0 || to == x.all[own.1]!.size then return (own.1,some (own.1,to.toNat))
  let to := (s.value : Int)+addend
  return (own.1,if to < 0 then none else x.locate r file k to.toNat)

/-- Another string of the file, which an offset from a symbol leads to, and where it leads in it. Strings are pieces of their own, so the image
can have them apart.

One past the end of the symbol's own string is still in that string, as C has it (`"abc"+4`), though the next one starts there. An offset
that leads to no string of the section counts from the symbol, as all others do. So does one from a symbol that can mean another file's
definition. On x86-64, Apple's linker does that for all external symbols.

A relocation can also name the section and an address in it. That can only mean the string which starts there, or at the end of the section
the last one. Compilers name the symbol when there is an offset. -/
def Pieces.other (x : Pieces) (r : Resolved) (file i : Nat) (addend : Int) : Option (Nat × Nat) := do
  let (own,to) ← x.string r file i addend
  let other ← to
  if other.1 == own then none
  return other

/-- How far the field of a difference lies behind the symbol that is taken away, in the same piece. -/
def Piece.behind (p : Piece) (f : ObjectFile) (q : Fixup) : Nat :=
  match q.kind.minus with
  | some (.symbol j) =>
    match f.symbols[j]? with
    | some m => match m.location with
      | .inside k => if k = p.section_ ∧ p.address ≤ m.value ∧ m.value ≤ p.address+q.offset then p.address+q.offset-m.value else 0
      | _ => 0
    | none => 0
  | _ => 0

/-- An offset that stays in the symbol's own string. -/
def Pieces.stays (x : Pieces) (r : Resolved) (file i : Nat) (addend : Int) : Bool :=
  (x.string r file i addend).any fun (own,to) => to.any (·.1 == own)

/-- The same for a difference. An assembler states `name - .` as the distance from the last symbol before the field, so the addend is less by
the way to there (`behind`). The object doesn't say which one is meant. If one of them leaves the string where it is, that is the one, since
then nobody asked for another string. Else it is the distance from the field, if that leads to a string at all. -/
def Pieces.apart (x : Pieces) (r : Resolved) (file i behind : Nat) (addend : Int) : Option (Nat × Int) :=
  if x.stays r file i addend || x.stays r file i (addend+behind) then none
  else match x.other r file i (addend+behind) with
    | some p => some (p.1,p.2-behind)
    | none => (x.other r file i addend).map fun p => (p.1,p.2)

/-- Without an offset, a symbol leads to itself. -/
theorem Pieces.apart_start (x : Pieces) (r : Resolved) (file i behind : Nat) : x.apart r file i behind 0 = none := by
  have whole : (∀ a, x.string r file i a = none) ∨ x.stays r file i 0 = true := by
    unfold Pieces.stays Pieces.string
    cases e : r.files[file]? with
    | none => exact .inl fun _ => rfl
    | some f =>
      cases e' : f.symbols[i]? with
      | none => exact .inl fun _ => by simp [e']
      | some s =>
        cases h : s.location with
        | inside k =>
          cases k' : f.sections[k]? with
          | none => exact .inl fun _ => by simp [e',h,k']
          | some q =>
            cases o : x.locate r file k s.value with
            | none => exact .inl fun _ => by simp [e',h,k',o]
            | some own =>
              by_cases g : (!isStrings q || s.external && (f.arch == .x64 || s.desc &&& 0x80 != 0)) = true
              · exact .inl fun _ => by simp only [Option.bind_eq_bind,Option.bind_some,e',h,k',g,ite_true,Option.bind_none]
              · exact .inr (by simp only [Option.bind_eq_bind,Option.bind_some,e',h,k',o,g]; simp)
        | _ => exact .inl fun _ => by simp [e',h]
  unfold Pieces.apart
  rcases whole with none_ | stays
  · simp [Pieces.other,none_]
  · simp [stays]

/-- The piece that one end leads to, if it is in this image, and how far from its start. -/
def Pieces.reach (x : Pieces) (r : Resolved) (file behind : Nat) : Target × Int → Option (Nat × Int)
  | (.section_ k,address) => if address < 0 then none else (x.locate r file k address.toNat).map fun p => (p.1,p.2)
  | (.symbol i,addend) =>
    match x.apart r file i behind addend with
    | some p => some p
    | none => (x.of r (r.home (r.referent file i))).map fun p => (p.1,p.2+addend)

namespace Job

/-- Whether the command lets other images find a name. -/
def shows (j : Job) (name : String) : Bool :=
  let o := j.options
  let any := fun (ps : List String) => ps.any (Options.matches_ · name)
  if o.exported.isEmpty && o.exportedFiles.isEmpty then !any o.unexported else any o.exported

/-- Whether other images can find a name that this one defines. -/
def visible (j : Job) (name : String) : Bool := (j.resolved.chosen name).any fun c => !c.claim.hidden && j.shows name

/-- Whether a linker may let other images find the name. -/
def perhaps (j : Job) (name : String) : Bool := (j.resolved.chosen name).any fun c => (!c.claim.hidden || c.claim.mixed) && j.shows name

/-- Whether dyld may replace the definition by another image's. -/
def shared (j : Job) (name : String) : Bool := (j.resolved.chosen name).any (·.claim.weak) && j.visible name

/-- Whether the image exports a name of its own, or one from a library
that it has under another name. -/
def reexport (j : Job) (name : String) : Bool :=
  let o := j.options
  o.kind == .library && match j.resolved.chosen name with
    | some _ => j.visible name || o.reexported.any (Options.matches_ · name)
    | none => (o.exported ++ o.reexported).any (Options.matches_ · name)

/-- The names that this image passes on from libraries, with the names there. -/
def reexports (j : Job) : List (String × String × Provider) :=
  let o := j.options
  let r := j.resolved
  let patterns := o.exported ++ o.reexported
  -- Libraries have many names, so only look through them for patterns.
  let names := if patterns.all Options.literal then patterns else patterns.filter Options.literal ++ r.offered.toList.map (·.1)
  let aliases := (r.table.globals.toList.map (·.name)).filter (r.aliased · |>.isSome)
  (((names ++ aliases).filter j.reexport).mergeSort (· ≤ ·)).eraseReps.filterMap fun name =>
    let target := r.follow name
    match r.home (.global target) with
    -- A name that dyld looks up anywhere is in no library that an export could lead to.
    | .outside p => if p.origin matches .library _ then some (name,target,p) else none
    | _ => none

/-- Names that the program cannot start without, because a file or the command line needs them. It can start without
one that it only passes on, but if that is all it does with the name, nobody said that it may be missing. -/
def strict (j : Job) : HashSet String :=
  let named := fun (weakly : Bool) (start : HashSet String) => j.resolved.files.foldl (init := start) fun out f =>
    f.symbols.foldl (init := out) fun out s =>
      if s.external && s.location matches .undefined && s.weakReference == weakly then out.insert (j.resolved.follow s.name) else out
  let weakly := named true {}
  named false (HashSet.ofList ((roots j.options).map j.resolved.follow ++ (j.reexports.map (·.2.1)).filter (!weakly.contains ·)))

/-- Whether unused code that other images can find has to stay. -/
def keeps (j : Job) : Bool := j.options.kind != .program || j.options.offering || !j.options.exported.isEmpty

/-- A piece whose global names were all defined elsewhere. -/
def lost (j : Job) (p : Piece) : Bool :=
  match p.file with
  | none => false
  | some file =>
    let names := p.symbols.toList.filterMap fun i => (j.resolved.files[file]!.symbols[i]?).filter (·.claim.isSome) |>.map (i,·)
    !names.isEmpty && names.all fun (i,s) => (j.resolved.chosen s.name).any fun c => c.file != file || c.symbol != i

/-- REFERENCED_DYNAMICALLY, or `.no_dead_strip`. -/
def pinned (s : Symbol) : Bool := s.kept || s.desc &&& 0x10 != 0

/-- What Apple's linkers cut into parts even if the object doesn't promise that its sections may be cut: pointers that dyld binds, and lists for the
Objective-C runtime. Compilers mark the lists with S_ATTR_NO_DEAD_STRIP. Without that both of Apple's linkers drop unused parts, and a class is missing. -/
def parted (p : Piece) : Bool :=
  p.flags%256 == 6 || p.segment == "__DATA" &&
    ["__objc_classrefs","__objc_catlist","__objc_nlcatlist","__objc_classlist","__objc_nlclslist"].any (p.name.startsWith ·)

/-- Whether a piece stays although nothing refers to it. A frame record never does. dyld runs initializers and terminators. It finds interposing tables and thread-local
initializers by their type as well, but Apple's linkers drop those that nothing pins if the object may be cut. -/
def root (j : Job) (p : Piece) : Bool :=
  if j.lost p || p.isFrame then false
  else if !j.options.collect then true
  else
    let type := p.flags%256
    [9,0xa].contains type || p.flags &&& 0x10000000 != 0 ||
      match p.file with
      | none => false
      | some file =>
        let f := j.resolved.files[file]!
        !f.atoms && !parted p || p.symbols.any fun i => (f.symbols[i]?).any fun s => pinned s || j.keeps && s.external && j.visible s.name

/-- The pieces that define the names which the command line asks for, and
those that other images find by an alias. No image finds a hidden definition, even if the command wants to export it. -/
def asked (j : Job) (x : Pieces) : List Nat :=
  let aliases := if !j.keeps then [] else
    (j.resolved.table.globals.toList.map (·.name)).filter fun name => (j.resolved.aliased name).isSome && j.visible name
  let seen := (exports j.options).filter fun name => !(j.resolved.chosen (j.resolved.follow name)).any (·.claim.hidden)
  let others := if j.options.kind == .program then j.options.entry :: j.options.wanted else j.options.wanted
  (others ++ seen ++ aliases).filterMap fun name => (x.of j.resolved (j.resolved.home (j.resolved.named name))).map (·.1)

/-- The pieces that each one's fixups lead to. -/
def targets (j : Job) (x : Pieces) (p : Piece) : List Nat :=
  match p.file with
  | none => []
  | some file => p.fixups.toList.flatMap fun q =>
    (ends j.resolved.files[file]! q (p.address+q.offset) ((field p.data q.offset q.kind.width).toOption.getD 0)).filterMap fun e =>
      (x.reach j.resolved file (p.behind j.resolved.files[file]! q) e).map (·.1)

/-- What each piece needs. A function needs its personality, exception
table and record in `__eh_frame`. S_ATTR_LIVE_SUPPORT turns the arrow round: whatever
such a piece refers to needs the piece. Frame records have it, but only their function needs them. -/
def edges (j : Job) (x : Pieces) : Array (List Nat) := Id.run do
  let mut out := x.all.map (j.targets x)
  for i in [0:x.all.size] do
    if x.all[i]!.flags &&& 0x8000000 != 0 && !x.all[i]!.isFrame then
      for t in out[i]! do out := out.modify t (i :: ·)
  for f in x.functions do
    let more := (f.personality.bind fun p => x.of j.resolved (j.resolved.home p)).toList ++ f.lsda.toList
    out := out.modify f.piece ((f.frame.map (·.1)).toList ++ more.map (·.1) ++ ·)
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
