import SystemLinkMeaning
import LinkReferenceSystemLimits

/-! What the choice of files, definitions and sections owes to the later stages, for every kind of x86-64 output. `Chosen` is what Bald
knows once names are bound and unused sections are gone. `Fits` compares it with the `Selection` of the Lean reference linker. It is
computed, and [the test](selection_stage.py) runs it on what Bald reports about its links. Which sections stay is Bald's choice: they only have to include
what the loader, the command and other modules use, and all that they refer to themselves. -/
namespace SystemLink.Stages
open Std Meaning

/-- A file by its name and the number of files before it that have the same name. The order can differ: in a group of archives, Bald
puts a member that is loaded later beside the others of its archive. GNU ld and the Lean linker put it last. -/
abbrev Unit := String × Nat

/-- Where the definition of a name is. -/
inductive Home where
  /-- By file, section and offset. -/
  | inside (file : Unit) (index offset : Nat)
  | absolute (value : Nat)
  /-- Tentative storage of this size and alignment. -/
  | tentative (size align : Nat)
  /-- By the name of the library and the version. -/
  | library (name : String) (version : Option String)
  /-- The linker gives it a value after the layout. -/
  | linker
  /-- Nothing defines it. -/
  | missing
  deriving DecidableEq, Repr, Inhabited

/-- A name that other modules find, with its version. The flag says that only references to this version find it. -/
abbrev Export := String × Option (String × Bool)

structure Chosen where
  /-- The objects of the link. A member of an archive has the name `archive(member)`. -/
  files : List Unit := []
  /-- The names of the libraries that the output asks for, in order. -/
  libraries : List String := []
  homes : HashMap String Home := {}
  /-- The visibility of each name with a definition in the output. -/
  visibility : HashMap String Nat := {}
  exports : HashSet Export := {}
  /-- By file and index. -/
  kept : HashSet (Unit × Nat) := {}
  /-- The names of the tentative storage that stays. -/
  storage : HashSet String := {}
  deriving Inhabited

namespace Chosen
variable (p : Selection) (c : Chosen)

/-- Files that the Lean linker adds, for tentative storage and for assignments, have such names. They come last. -/
def added (f : ObjectFile) : Bool := f.path.startsWith "<" || f.path == "--defsym"

/-- Tell files of the same name apart. -/
def numbered (names : List String) : List Unit :=
  (names.foldl (init := (([] : List Unit),({} : HashMap String Nat))) fun (out,seen) name =>
    let n := seen.getD name 0
    ((name,n) :: out,seen.insert name (n+1))).1.reverse

/-- What the files of the Lean linker are called. -/
def units : Array Unit := (numbered (p.link.source.files.map (·.path)).toList).toArray

def called (f : Nat) : Unit := (units p)[f]!

/-- What the Lean linker chose for a name. -/
def homeIn (us : Array Unit) (k : Key) : Home := match p.link.place k with
  | .missing => .missing
  | .absolute n => .absolute n
  | .layout _ => .linker
  | .shared l i =>
    let lib := p.link.source.libraries[l]!
    .library lib.soname lib.symbols[i]!.version
  | .inside f n offset =>
    let file := p.link.source.files[f]!
    if file.path == "<common>" then .tentative file.sections[n]!.size file.sections[n]!.align else .inside us[f]! n offset

def home (k : Key) : Home := homeIn p (units p) k

/-- Bald keeps this section. -/
def keepsIn (us : Array Unit) (s : Section) : Bool :=
  let file := p.link.source.files[s.1]!
  if file.path == "<common>" then file.symbols.any fun y => y.location == .inside s.2 && c.storage.contains y.name
  else c.kept.contains (us[s.1]!,s.2)

def keeps (s : Section) : Bool := c.keepsIn p (units p) s

/-- The sections that the Lean linker has. Bald can keep more. Those have no part in the claim about a file. -/
def known : HashSet Section := .ofArray (p.atoms.map fun a => (a.file,a.data.index))

/-- The sections with the definition of a symbol. -/
def target (all : HashSet Section) (k : Key) : List Section := match p.link.place k with
  | .inside f n _ => if all.contains (f,n) then [(f,n)] else []
  | _ => []

/-- An input section before any change. -/
def original (a : Atom) : Contribution := p.link.source.files[a.file]!.sections[a.data.index]!

/-- The unwind records of a section that describe kept code, each with the relocations that count for it. -/
def frames (keeps : Section → Bool) (a : Atom) : List (Array Reloc) :=
  let d := original p a
  if !Frames.named d then [] else match Frames.records d with
    | .error _ => []
    | .ok all => (all.filter (Live.describes p.link.source.files[a.file]! fun n => keeps (a.file,n))).toList.map fun r =>
      r.relocs ++ (r.cie.bind fun at_ => (all.find? (·.start == at_)).map (·.relocs)).getD #[]

/-- The relocations that the output has to satisfy, by file. -/
def uses : List (Nat × Reloc) :=
  let us := units p
  p.atoms.toList.flatMap fun a =>
  if Frames.named a.data then (frames p (c.keepsIn p us) a).flatMap fun rs => rs.toList.map (a.file,·)
  else if c.keepsIn p us (a.file,a.data.index) then (original p a).relocs.toList.map (a.file,·) else []

/-- Names that count although no relocation has to use them: the entry point, the first and the last
routine, those of `-u`, and what other modules can find. -/
def roots : List Key := ((p.options.entry.getD "_start" :: p.options.init :: p.options.fini :: p.options.undefined).filterMap (p.link.source.index[·]?)) ++ exported p.options p.link

/-- An exported name as another module sees it. -/
def exportOf (k : Key) : Export :=
  let name := match p.link.definition k with | some (_,y) => y.name | none => p.link.name k
  ((splitVersion name).1,(ownVersion p.plan k).filter (!·.1.isEmpty))

/-- What Bald exports of the names that a program may export. -/
def offered : List Key := (exportable p.options p.link).filter fun k => c.exports.contains (exportOf p k)

/-- The names whose definitions the later stages rely on. -/
def used : List Key := (roots p ++ c.offered p ++ (c.uses p).map fun (x : Nat × Reloc) => p.link.key x.1 x.2.symbol).filter p.link.isGlobal

/-- Linkers export these without being asked. Nobody relies on them. -/
def incidental (x : Export) : Bool :=
  limits.contains x.1 || x.1.startsWith "__start_" || x.1.startsWith "__stop_" ||
    x.2.any (·.1 == x.1) ||
    -- Another name of a library's variable that the program has a copy of. `Case.alias` says that it is one.
    p.link.source.libraries.any (·.symbols.any fun y => y.defined && y.kind == 1 && y.name == x.1 && x.2.all fun v => y.version == some v.1) ||
    p.link.source.files.any fun f => f.symbols.any fun y => (splitVersion y.name).1 == x.1 && y.binding != 0 && match y.location with
      | .inside j => !f.sections[j]!.alloc
      | _ => false

/-! ## The conditions -/

def sameFiles : Bool := 
  let theirs := numbered ((p.link.source.files.filter (!added ·)).map (·.path)).toList
  c.files.length == theirs.length && theirs.all (HashSet.ofList c.files).contains

def sameLibraries : Bool := p.link.source.loads (c.libraries.map fun n => some (letters n))

/-- The names with another definition than in the Lean linker. -/
def moved : List Key :=
  let us := units p
  (c.used p).filter fun k => c.homes[p.link.name k]? != some (homeIn p us k)

/-- Exported names with another visibility. For the rest it does not matter, since no other module sees them. -/
def shown : List Key := (exportable p.options p.link).filter fun k =>
  (c.visibility[p.link.name k]?).any (· != p.plan.visibility k % 4)

/-- Names that others cannot find, or should not. -/
def misexported : List Export :=
  let own := HashSet.ofList ((exported p.options p.link).map (exportOf p))
  let may := HashSet.ofList ((exportable p.options p.link).map (exportOf p))
  own.toList.filter (!c.exports.contains ·) ++ c.exports.toList.filter fun x => !may.contains x && !incidental p x

/-- The sections between `__start_x` and `__stop_x`. A program that uses one of these names walks over all of them. -/
def between (k : Key) : List Section := match p.link.place k with
  | .layout _ => match Live.Graph.bounds (p.link.name k) with
    | some x => (p.atoms.filter fun a => a.data.name == x && a.data.size != 0).toList.map fun a => (a.file,a.data.index)
    | none => []
  | _ => []

/-- GCC's startup code walks this table between two symbols of its own, so all parts stay or none. -/
def clones : List Section :=
  let all := (p.atoms.filter fun a => a.data.name == ".tm_clone_table" && a.data.size != 0).toList.map fun a => (a.file,a.data.index)
  if all.any (c.keeps p) then all else []

/-- Sections that are gone but needed: without being named, for a root, or for something else that is there. -/
def lost : List Section :=
  let us := units p
  let all := known p
  let implicit := (p.atoms.filter fun a => a.data.size != 0 && !Frames.named a.data && Live.implicit a.data).toList.map fun a => (a.file,a.data.index)
  (implicit ++ c.clones p ++ (roots p ++ c.offered p ++ (c.uses p).map fun (x : Nat × Reloc) => p.link.key x.1 x.2.symbol).flatMap fun k => target p all k ++ between p k).filter (!c.keepsIn p us ·)

def conditions : List (String × Bool) := [
  ("files",c.sameFiles p),("libraries",c.sameLibraries p),("definitions",(c.moved p).isEmpty),("visibility",(c.shown p).isEmpty),
  ("exports",(c.misexported p).isEmpty),("kept sections",(c.lost p).isEmpty)]

def Fits : Prop := ∀ x ∈ c.conditions p, x.2 = true

/-- The program has each section that Bald keeps and a loader maps. -/
def Within : Prop := ∀ f n, Live.candidate p.link.source f n = true → c.keeps p (f,n) = true → (f,n) ∈ p.sections

/-- What Bald keeps besides the program. -/
def extra : List Section :=
  let us := units p
  let known := p.sections
  (List.range p.link.source.files.size).flatMap fun f => (List.range p.link.source.files[f]!.sections.size).filterMap fun n =>
    if Live.candidate p.link.source f n && !Frames.named p.link.source.files[f]!.sections[n]! && !known.contains (f,n) && c.keepsIn p us (f,n) then some (f,n) else none

instance : Decidable (c.Fits p) := inferInstanceAs (Decidable (∀ x ∈ c.conditions p, x.2 = true))

/-- Every used name has the same definition. -/
theorem Fits.home {p : Selection} {c : Chosen} (h : c.Fits p) {k : Key} (used : k ∈ c.used p) : c.homes[p.link.name k]? = some (Chosen.home p k) := by
  have none_ : (c.moved p).isEmpty = true := h _ (List.getElem_mem (l := c.conditions p) (n := 2) (by simp [conditions]))
  have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp none_) k used
  simpa [Chosen.home] using this

/-- A kept section refers to kept sections only. -/
theorem Fits.closed {p : Selection} {c : Chosen} (h : c.Fits p) {f : Nat} {r : Reloc} {s : Section} (used : (f,r) ∈ c.uses p)
    (to : s ∈ target p (known p) (p.link.key f r.symbol)) : c.keeps p s = true := by
  have none_ : (c.lost p).isEmpty = true := h _ (List.getElem_mem (l := c.conditions p) (n := 5) (by simp [conditions]))
  have empty := List.isEmpty_iff.mp none_
  unfold lost at empty
  apply Classical.byContradiction
  intro gone
  have mem : s ∈ (([] : List Section)) := by
    rw [← empty]
    simp only [List.mem_filter,List.mem_append,List.mem_flatMap,List.mem_map]
    exact ⟨.inr ⟨_,.inr ⟨(f,r),used,rfl⟩,.inl to⟩,by simpa [keeps] using gone⟩
  cases mem

/-- The Lean linker's choice for inputs that are already open. Streams 121 and 128 say that Bald opens the same ones. -/
def choose (o : Options) (inputs : List Input) (named : List Nat) : Result Selection := do
  let (fate,index) ← settleNames o inputs
  let (fate,atoms) ← trim inputs fate index
  return ⟨fate.options,fate.link,atoms.toArray,.ofList named,[]⟩

/-- The links that the claim is about: `System.beyond` does not name them, and the Lean linker accepts their relocations. -/
def Settled (o : Options) (inputs : List Input) (named : List Nat) (p : Selection) : Prop :=
  choose o inputs named = .ok p ∧ LinkReference.System.beyond inputs p = none ∧ ∃ q, Plan.scan p.options p.link p.atoms = .ok q

/-- What stream 122 proves. -/
structure Claim (select : Options → List Input → Option Chosen) : Prop where
  /-- Bald can keep more sections, if the Lean linker dropped them only because of `--gc-sections`. They have to fit, too. -/
  sound : ∀ o inputs named p c, Settled o inputs named p → select o inputs = some c → ∃ extra, p.allows extra = true ∧ c.Fits (p.grown extra) ∧ c.Within (p.grown extra)
  complete : ∀ o inputs named p, Settled o inputs named p → (select o inputs).isSome

end Chosen
end SystemLink.Stages
