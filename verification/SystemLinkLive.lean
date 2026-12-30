import SystemLinkResolve
import SystemLinkFrames
import SystemLinkTraces
import CoreLinkLive

/-! The sections that reach the output, in input order. Without
section collection these are all selected sections. -/
namespace SystemLink
open Std

/-- Global symbols come first, then the symbol table of each file. -/
abbrev Key := Nat

structure Linkage where
  source : Resolved
  bases : Array Nat
  deriving Inhabited

inductive Place where
  | missing
  | absolute (value : Nat)
  | inside (file index offset : Nat)
  | shared (library symbol : Nat)
  | layout (moves : Bool)
  deriving DecidableEq, Repr, Inhabited

namespace Linkage

/-- Give each tentative definition its own zero-filled section in one
extra file, so that later stages only see ordinary definitions. -/
def allocate (r : Resolved) : Resolved := Id.run do
  let id := r.files.size
  let mut sections : Array Contribution := #[⟨0,"",0,0,1,0,0,0,.empty,#[]⟩]
  let mut symbols : Array InputSymbol := #[⟨"",0,0,0,.undefined,0,0,0⟩]
  let mut names : Array (Option Nat) := #[none]
  let mut globals := r.globals
  for k in [:r.globals.size] do
    if let .common size align := r.globals[k]!.owner then
      let n := sections.size
      -- Selectors of a script see the first file that asks for the most.
      let owner := r.files.findIdx fun f => f.symbols.any fun s =>
        s.location == .common && s.size == size && s.name == r.globals[k]!.name
      sections := sections.push ⟨n,".bss",8,3,align,size,0,owner,.empty,#[]⟩
      symbols := symbols.push ⟨r.globals[k]!.name,1,1,0,.inside n,0,size,0⟩
      names := names.push (some k)
      globals := globals.modify k fun g => {g with owner := .regular id n}
  if sections.size == 1 then return r
  return {r with globals, names := r.names.push names, dropped := r.dropped.push {}, storage := some id
                 files := r.files.push ⟨"<common>",r.machine,0,sections,symbols,[],[],3,[],false,.empty,#[],false⟩}

def make (r : Resolved) : Linkage := Id.run do
  let source := allocate r
  let mut bases := #[]
  let mut n := source.globals.size
  for f in source.files do
    bases := bases.push n
    n := n+f.symbols.size
  return {source, bases}

variable (l : Linkage)

def key (file symbol : Nat) : Key :=
  (l.source.names[file]![symbol]!).getD (l.bases[file]!+symbol)

/-- Halve a range of files, keeping `low` at or before the key. -/
def search (k : Key) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | fuel+1, low, high =>
    if high ≤ low+1 then low else
      let mid := (low+high)/2
      if l.bases[mid]! ≤ k then search k fuel mid high else search k fuel low mid

/-- The file and index of a key above the globals. -/
def origin (k : Key) : Nat × Nat :=
  let f := l.search k (l.bases.size.log2+2) 0 l.bases.size
  (f,k-l.bases[f]!)

def isGlobal (k : Key) : Bool := k < l.source.globals.size

/-- The defining row in an object, if there is one. -/
def definition (k : Key) : Option (Nat × InputSymbol) :=
  if l.isGlobal k then
    match l.source.globals[k]!.owner with
    | .regular f s => some (f,l.source.files[f]!.symbols[s]!)
    | _ => none
  else
    let (f,s) := l.origin k
    some (f,l.source.files[f]!.symbols[s]!)

def place (k : Key) : Place :=
  let own := fun (f : Nat) (s : InputSymbol) =>
    match s.location with
    | .absolute => .absolute s.value
    | .inside n => .inside f n s.value
    | _ => .missing
  if l.isGlobal k then
    match l.source.globals[k]!.owner with
    | .shared a b => .shared a b
    | .layout moves => .layout moves
    | _ => ((l.definition k).map fun (f,s) => own f s).getD .missing
  else ((l.definition k).map fun (f,s) => own f s).getD .missing

def name (k : Key) : String :=
  if l.isGlobal k then l.source.globals[k]!.name else
    match l.definition k with
    | some (f,s) =>
      if !s.name.isEmpty then s.name else
        match s.location with
        | .inside n => l.source.files[f]!.sections[n]!.name
        | _ => "local symbol"
    | none => "local symbol"

end Linkage

/-- One contribution with the frames of dead code removed. -/
structure Atom where
  file : Nat
  data : Contribution
  deriving Inhabited

namespace Live

/-- Merged separately, or a request rather than contents. -/
def consumed (c : Contribution) : Bool :=
  c.kind == 7 && (c.name == propertyName || c.name == ".note.gnu.build-id") || Traces.named c

/-- Run by the loader or the startup code without being named. -/
def implicit (c : Contribution) : Bool :=
  c.kind == 14 || c.kind == 15 || c.kind == 16 || c.kind == 7 || c.flags &&& 0x200000 != 0 ||
    [".init",".fini",".ctors",".dtors",".jcr"].contains c.name ||
    c.name.startsWith ".ctors." || c.name.startsWith ".dtors." ||
    c.name.startsWith ".init_array" || c.name.startsWith ".fini_array"

/-- A section that can reach the output. -/
def candidate (r : Resolved) (f n : Nat) : Bool :=
  let c := r.files[f]!.sections[n]!
  c.alloc && !consumed c && !r.dropped[f]!.contains n

/-- Collect the lists of each key. -/
def gather [BEq κ] [Hashable κ] (rows : List (κ × List ν)) : HashMap κ (List ν) :=
  rows.foldl (fun m (k,xs) => m.insert k (xs ++ m.getD k [])) {}

/-- A candidate with its place, and its records if it holds frames. -/
structure Piece where
  file : Nat
  index : Nat
  data : Contribution
  records : Array Frames.Record
  deriving Inhabited

/-- Every section by file and index. -/
def places (r : Resolved) : List (Nat × Nat) :=
  (List.range r.files.size).flatMap fun f => (List.range r.files[f]!.sections.size).map (f,·)

/-- The candidate at a place. -/
def piece (l : Linkage) (at_ : Nat × Nat) : Result Piece :=
  let file := l.source.files[at_.1]!
  let data := file.sections[at_.2]!
  if Frames.named data then
    match Frames.records data l.source.machine with
    | .ok records =>
      if records.all (Frames.within data) then .ok ⟨at_.1,at_.2,data,records⟩ else .error s!"{file.path}: invalid .eh_frame record"
    | .error e => .error s!"{file.path}: {e}"
  else .ok ⟨at_.1,at_.2,data,#[]⟩

def pieces (l : Linkage) : Result (List Piece) :=
  ((places l.source).filter fun (f,n) => candidate l.source f n).mapM (piece l)

/-- What each section needs, with the sections of all files numbered in
one sequence. -/
structure Graph where
  link : Linkage
  /-- The number of the first section of each file. -/
  bases : Array Nat
  /-- The file and index of each section. -/
  origin : Array (Nat × Nat)
  /-- Sections whose name has automatic boundary symbols. -/
  bounded : HashMap String (List Nat) := {}
  /-- Section groups live as a unit, and SHF_LINK_ORDER sections with the
  one they describe. -/
  partners : HashMap Nat (List Nat) := {}
  /-- Exception tables and personality routines that live code needs, as
  relocations of its unwind records. -/
  frames : HashMap Nat (List (Nat × Reloc)) := {}

namespace Graph
variable (g : Graph)

def number (f n : Nat) : Nat := g.bases[f]!+n

/-- The number of a section, if there is one with this index. -/
def here (f n : Nat) : List Nat :=
  if f < g.link.source.files.size && n < g.link.source.files[f]!.sections.size then [g.number f n] else []

/-- The name X of a symbol `__start_X` or `__stop_X`. -/
def bounds (name : String) : Option String :=
  ((name.dropPrefix? "__start_").or (name.dropPrefix? "__stop_")).map (·.toString)

def target (file symbol : Nat) : List Nat :=
  let k := g.link.key file symbol
  match g.link.place k with
  | .inside f n _ => g.here f n
  | .layout _ => ((bounds (g.link.name k)).bind (g.bounded[·]?)).getD []
  | _ => []

def targets (file : Nat) (r : Reloc) : List Nat :=
  g.target file r.symbol ++ r.less.elim [] (g.target file)

def next (x : Nat) : List Nat :=
  let (f,n) := g.origin[x]!
  let c := g.link.source.files[f]!.sections[n]!
  c.relocs.toList.flatMap (g.targets f) ++ g.partners.getD x [] ++
    (g.frames.getD x []).flatMap fun (f,r) => g.targets f r

/-- The relocations of a frame description and its CIE, for the code that it
describes. -/
def described (p : Piece) : List (Nat × List (Nat × Reloc)) :=
  p.records.toList.flatMap fun r =>
    match r.cie, r.relocs.find? (·.offset == r.start+8) with
    | some at_, some pc =>
      let all := (r.relocs ++ ((p.records.find? (·.start == at_)).map (·.relocs)).getD #[]).toList.map (p.file,·)
      (g.targets p.file pc).map (·,all)
    | _, _ => []

/-- With `lld`, the symbols around a section do not keep pieces that
describe another section. -/
def make (l : Linkage) (lld : Bool) (pieces : List Piece) : Graph :=
  let bases := l.source.files.foldl (init := (#[],0)) (fun (out,n) f => (out.push n,n+f.sections.size)) |>.1
  let g : Graph := {link := l, bases, origin := (places l.source).toArray}
  let ordinary := pieces.filter fun p => !Frames.named p.data
  let bounded := gather <| ordinary.filterMap fun p =>
    if Resolved.identifier p.data.name && !(lld && p.data.flags &&& 0x80 != 0) then some (p.data.name,[g.number p.file p.index]) else none
  let linked := ordinary.filterMap fun p =>
    if p.data.flags &&& 0x80 != 0 && p.data.link < l.source.files[p.file]!.sections.size then
      some (g.number p.file p.data.link,[g.number p.file p.index]) else none
  let grouped := (List.range l.source.files.size).flatMap fun f => l.source.files[f]!.groups.flatMap fun m =>
    let m := m.filter (· < l.source.files[f]!.sections.size)
    m.map fun n => (g.number f n,m.map (g.number f))
  let g := {g with bounded, partners := gather (linked ++ grouped)}
  {g with frames := gather (pieces.flatMap g.described)}

def roots (kept : List Key) (pinned : Nat → Contribution → Bool) (pieces : List Piece) : List Nat :=
  (kept.flatMap fun k => match g.link.place k with
    | .inside f n _ => g.here f n
    | _ => []) ++
  (pieces.filter fun p => !Frames.named p.data && (implicit p.data || pinned p.file p.data)).map fun p => g.number p.file p.index

end Graph

/-- Whether a frame description belongs to code that stays. Code in a losing
group belongs to the object that lost it, even when its global name now refers
to the winning copy. -/
def describes (file : ObjectFile) (present : Nat → Bool) (x : Frames.Record) : Bool :=
  x.cie.isSome && x.subject.toOption.any fun pc =>
    match file.symbols[pc.symbol]!.location with
    | .inside n => present n
    | _ => false

/-- What stays of one candidate. -/
def Piece.keep (l : Linkage) (present : Nat → Nat → Bool) (p : Piece) : Result (Option Atom) :=
  if !Frames.named p.data then .ok (if present p.file p.index then some ⟨p.file,p.data⟩ else none) else do
    let file := l.source.files[p.file]!
    CoreLink.each p.records.toList fun x =>
      if x.cie.isNone then .ok () else (x.subject.map fun _ => ()).mapError fun e => s!"{file.path}: {e}"
    let c := Frames.rebuild p.data p.records (describes file (present p.file)) l.source.machine
    -- An empty section carries the label for the start of the table.
    return if p.data.size == 0 || c.size != 0 then some ⟨p.file,c⟩ else none

/-- `kept` names globals which must survive collection, and `pinned`
chooses sections. -/
def select (l : Linkage) (gc lld : Bool) (kept : List Key) (pinned : Nat → Contribution → Bool) :
    Result (Array Atom) := do
  let all ← pieces l
  let g := Graph.make l lld all
  let live := if gc then (CoreLink.Live.needed g.origin.size g.next (g.roots kept pinned all)).toArray
    else Array.replicate g.origin.size true
  let present := fun (f n : Nat) => candidate l.source f n && live[g.number f n]!
  return ((← all.mapM (Piece.keep l present)).filterMap id).toArray

end Live
end SystemLink
