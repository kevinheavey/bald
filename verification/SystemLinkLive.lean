import SystemLinkResolve
import SystemLinkFrames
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
  return {r with globals, names := r.names.push names, dropped := r.dropped.push {}
                 files := r.files.push ⟨"<common>",r.machine,0,sections,symbols,[],[],3,[],false,.empty,#[]⟩}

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
private def search (k : Key) : Nat → Nat → Nat → Nat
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
  c.kind == 7 && (c.name == propertyName || c.name == ".note.gnu.build-id")

/-- Run by the loader or the startup code without being named. -/
def implicit (c : Contribution) : Bool :=
  c.kind == 14 || c.kind == 15 || c.kind == 16 || c.kind == 7 || c.flags &&& 0x200000 != 0 ||
    [".init",".fini",".ctors",".dtors",".jcr"].contains c.name ||
    c.name.startsWith ".ctors." || c.name.startsWith ".dtors." ||
    c.name.startsWith ".init_array" || c.name.startsWith ".fini_array"

/-- What each section needs, with the sections of all files numbered in
one sequence. -/
private structure Graph where
  link : Linkage
  /-- The number of the first section of each file. -/
  bases : Array Nat
  /-- The file and index of each section. -/
  origin : Array (Nat × Nat)
  /-- Sections whose name has automatic boundary symbols. -/
  bounded : HashMap String (List Nat)
  /-- Section groups live as a unit, and SHF_LINK_ORDER sections with the
  one they describe. -/
  partners : HashMap Nat (List Nat)
  /-- Exception tables and personality routines that live code needs, as
  relocations of its unwind records. -/
  frames : HashMap Nat (List (Nat × Reloc))

private def Graph.target (g : Graph) (file symbol : Nat) : List Nat :=
  let k := g.link.key file symbol
  match g.link.place k with
  | .inside f n _ => [g.bases[f]!+n]
  | .layout _ =>
    let name := g.link.name k
    let part := (name.dropPrefix? "__start_").or (name.dropPrefix? "__stop_")
    (part.bind fun s => g.bounded[s.toString]?).getD []
  | _ => []

private def Graph.targets (g : Graph) (file : Nat) (r : Reloc) : List Nat :=
  g.target file r.symbol ++ r.less.elim [] (g.target file)

private def Graph.next (g : Graph) (x : Nat) : List Nat :=
  let (f,n) := g.origin[x]!
  let c := g.link.source.files[f]!.sections[n]!
  c.relocs.toList.flatMap (g.targets f) ++ g.partners.getD x [] ++
    (g.frames.getD x []).flatMap fun (f,r) => g.targets f r

/-- Attach the relocations of each frame description and its CIE to the
code that it describes. -/
private def Graph.describe (g : Graph) (rows : Array (Array (Nat × Array Frames.Record))) : Graph := Id.run do
  let mut frames := g.frames
  for f in [:rows.size] do
    for (_,rs) in rows[f]! do
      for r in rs do
        let some at_ := r.cie | continue
        let some pc := r.relocs.find? (·.offset == r.start+8) | continue
        let all := (r.relocs ++ ((rs.find? (·.start == at_)).map (·.relocs)).getD #[]).toList.map (f,·)
        for x in g.targets f pc do frames := frames.insert x (all ++ frames.getD x [])
  return {g with frames}

/-- `kept` names globals which must survive collection, and `pinned`
chooses sections. With `lld`, the symbols around a section do not keep pieces that
describe another section. -/
def select (l : Linkage) (gc lld : Bool) (kept : List Key) (pinned : Nat → Contribution → Bool) :
    Result (Array Atom) := do
  let r := l.source
  let candidate := fun (f : Nat) (c : Contribution) =>
    c.alloc && !consumed c && !r.dropped[f]!.contains c.index
  let mut bases := #[]
  let mut origin := #[]
  for f in [:r.files.size] do
    bases := bases.push origin.size
    for n in [:r.files[f]!.sections.size] do origin := origin.push (f,n)
  let mut frames := #[]
  let mut roots := kept.filterMap fun k =>
    match l.place k with
    | .inside f n _ => some (bases[f]!+n)
    | _ => none
  let mut bounded : HashMap String (List Nat) := {}
  let mut partners : HashMap Nat (List Nat) := {}
  for f in [:r.files.size] do
    let file := r.files[f]!
    let base := bases[f]!
    let mut rows := #[]
    for c in file.sections do
      if !candidate f c then continue
      if Frames.named c then
        rows := rows.push (c.index,← (Frames.records c l.source.machine).mapError fun e => s!"{file.path}: {e}")
      else
        let x := base+c.index
        if implicit c || pinned f c then roots := x :: roots
        if Resolved.identifier c.name && !(lld && c.flags &&& 0x80 != 0) then bounded := bounded.insert c.name (x :: bounded.getD c.name [])
        if c.flags &&& 0x80 != 0 then
          partners := partners.insert (base+c.link) (x :: partners.getD (base+c.link) [])
    frames := frames.push rows
    for g in file.groups do
      let g := g.map (base+·)
      for x in g do partners := partners.insert x (g ++ partners.getD x [])
  let live := if gc then
      let graph := Graph.describe ⟨l,bases,origin,bounded,partners,{}⟩ frames
      (CoreLink.Live.needed origin.size graph.next roots).toArray
    else Array.replicate origin.size true
  let present := fun (f : Nat) (n : Nat) =>
    candidate f r.files[f]!.sections[n]! && live[bases[f]!+n]!
  let mut out := #[]
  for f in [:r.files.size] do
    let file := r.files[f]!
    for c in file.sections do
      if !candidate f c then continue
      if !Frames.named c then
        if present f c.index then out := out.push ⟨f,c⟩
        continue
      let some (_,rs) := frames[f]!.find? (·.1 == c.index) | continue
      -- Code in a losing group belongs to the object that lost it, even
      -- when its global name now refers to the winning copy.
      let mut alive : HashSet Nat := {}
      for x in rs do
        if x.cie.isNone then continue
        let pc ← x.subject.mapError fun e => s!"{file.path}: {e}"
        match file.symbols[pc.symbol]!.location with
        | .inside n => if present f n then alive := alive.insert x.start
        | _ => pure ()
      -- An empty section carries the label for the start of the table.
      let used := c.size == 0
      let c := Frames.rebuild c rs (fun x => alive.contains x.start) l.source.machine
      if used || c.size != 0 then out := out.push ⟨f,c⟩
  return out

end Live
end SystemLink
