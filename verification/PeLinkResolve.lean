import PeLinkInput
import CoreLinkTable
import CoreLinkSearch
import CoreLinkCommand

/-! Choose the files that take part and one definition for each global name.
The core keeps the table and searches the libraries. This module says what
COFF symbols offer and how COMDAT groups compete. -/
namespace PeLink
open CoreLink
open Std

/-- Whether other files can see the symbol. -/
def Symbol.isGlobal (s : Symbol) : Bool := s.storage == 2 || s.storage == 105

/-- What competes for a name. -/
inductive Claim where
  | regular
  /-- The leader of a COMDAT group, with what its selection compares. -/
  | comdat (selection : Selection) (data : ByteArray) (size checksum : Nat)
  | common (size : Nat)
  | absolute (value : Nat)
  /-- From a short import record. -/
  | imported
  /-- A weak external, which stands for its fallback. -/
  | fallback
  deriving Inhabited

/-- The first definition stands unless the newcomer is a larger member of
a `largest` group or a larger tentative one. Anything defined beats tentative
storage, and an object's own definition beats an import. Every other
definition beats a fallback, but as in LLD none is loaded from a library
once there is a fallback. -/
def Claim.join : Join Claim := fun name old new =>
  let clash := .error s!"duplicate symbol {name}"
  match old, new with
  | _, .fallback => .ok (false,old)
  | .fallback, _ => .ok (true,new)
  | .comdat s a n c, .comdat t b m d =>
    if s != t && !([s,t].all fun x => x == .any || x == .largest) then .error s!"COMDAT groups of {name} disagree" else
    match s, t with
    | .noDuplicates, _ => clash
    | .sameSize, _ => if n == m then .ok (false,old) else clash
    | .exactMatch, _ => if n == m && c == d && a == b then .ok (false,old) else clash
    | .largest, _ | _, .largest => .ok (n < m,if n < m then new else old)
    | .newest, _ => .error s!"COMDAT group of {name} asks for the newest file"
    | _, _ => .ok (false,old)
  | .common n, .common m => .ok (n < m,if n < m then new else old)
  | .common _, .imported | .imported, .imported => .ok (false,old)
  | .common _, _ => .ok (true,new)
  | _, .common _ => .ok (false,old)
  | .absolute a, .absolute b => if a == b then .ok (false,old) else clash
  | .imported, _ => .ok (true,new)
  | _, .imported => .ok (false,old)
  | _, _ => clash

/-- The section whose group the symbol leads. -/
def ObjectFile.leads (o : ObjectFile) (k : Nat) : Option Comdat :=
  match (o.symbols[k]!).location with
  | .inside n => ((o.sections[n]?).bind (·.comdat)).filter (·.leader == some k)
  | _ => none

/-- Sections of groups that lost to an earlier file, `largest` groups apart,
since a later file can still win one of those. -/
def ObjectFile.losers (o : ObjectFile) (t : Table Claim) : HashSet Nat := Id.run do
  let mut out := {}
  for n in [:o.sections.size] do
    if let some c := o.sections[n]!.comdat then
      if let some k := c.leader then
        let s := o.symbols[k]!
        if s.isGlobal && c.selection != .largest && ((t.find? s.name).bind (·.chosen)).any (fun d => d.claim matches .comdat ..) then
          out := out.insert n
  return out

/-- What a symbol offers to other files. A leader always competes, so that
the groups are compared. The other symbols of a losing group do not. -/
def ObjectFile.offer (o : ObjectFile) (lost : HashSet Nat) (k : Nat) : Option (Offer Claim) := do
  let s ← o.symbols[k]?
  if !s.isGlobal then none else
  match s.location with
  | .undefined => if s.weak.isSome then some ⟨s.name,k,.fallback⟩ else none
  | .absolute => some ⟨s.name,k,.absolute s.value⟩
  | .common => some ⟨s.name,k,.common s.value⟩
  | .debug => none
  | .inside n =>
    if let some c := o.leads k then
      let x := o.sections[n]!
      some ⟨s.name,k,.comdat c.selection x.data x.size c.checksum⟩
    else if lost.contains n then none else some ⟨s.name,k,.regular⟩

/-- Whether a symbol needs a definition from elsewhere. -/
def Symbol.needs (s : Symbol) : Bool := s.isGlobal && s.location == .undefined && s.weak.isNone

def ObjectFile.summary (o : ObjectFile) (lost : HashSet Nat) : Summary Claim :=
  let rows := List.range o.symbols.size
  ⟨o.path,(rows.filterMap (o.offer lost)).toArray,(rows.filterMap fun k =>
    (o.symbols[k]?.filter Symbol.needs).map fun s => ⟨s.name,k,true,true⟩).toArray⟩

/-- Names that the object's `.drectve` text asks for with `/include:`. -/
def ObjectFile.includes (o : ObjectFile) : List String :=
  (o.directives.flatMap Command.splitWindows).filterMap fun arg =>
    if ["/include:","-include:"].contains (arg.take 9).toString.toLower then some (arg.drop 9).toString else none

/-- Row 0 is the address slot and row 1 the function or constant itself. -/
def ImportFile.summary (i : ImportFile) : Summary Claim :=
  let slot : Offer Claim := ⟨"__imp_" ++ i.symbol,0,.imported⟩
  ⟨i.path,if i.kind == .data then #[slot] else #[slot,⟨i.symbol,1,.imported⟩],#[]⟩

inductive Candidate where
  | object (file : ObjectFile) (always : Bool) (summary : Summary Claim)
  | import (file : ImportFile) (always : Bool) (summary : Summary Claim)
  | other (path reason : String) (always : Bool)

def Input.candidates (always : Bool) : Input → List Candidate
  | .object f => [.object f always (f.summary {})]
  | .import f => [.import f always f.summary]
  | .other path reason => [.other path reason always]
  | .archive _ members whole => go whole members.toList
where go (always : Bool) : List Input → List Candidate
  | [] => []
  | x::xs => x.candidates always ++ go always xs

/-- A file of the link. -/
inductive Loaded where
  | object (file : ObjectFile)
  | import (file : ImportFile)
  deriving Inhabited

/-- The files chosen so far, numbered as in the table. -/
structure Resolved where
  table : Table Claim := {}
  files : Array Loaded := #[]
  /-- Names that the command line or a file asks for. -/
  roots : List String := []
  deriving Inhabited

namespace Resolved

def wants (r : Resolved) : Candidate → Bool
  | .object _ always s | .import _ always s => always || r.table.wants s
  | .other _ _ always => always

def ask (r : Resolved) (names : List String) : Result Resolved := do
  return {r with table := ← r.table.need (names.map fun name => ⟨name,0,true,true⟩), roots := names ++ r.roots}

def load (r : Resolved) : Candidate → Result Resolved
  | .object f _ s => do
    let lost := f.losers r.table
    let table ← r.table.add Claim.join (if lost.isEmpty then s else f.summary lost)
    ask {r with table, files := r.files.push (.object f)} f.includes
  | .import f _ s => return {r with table := ← r.table.add Claim.join s, files := r.files.push (.import f)}
  | .other path reason _ => .error s!"{path}: {reason}"

def search : Search Resolved Candidate := ⟨wants,load⟩

/-- Resolve everything as one group, since Windows linkers go back to
earlier libraries. `roots` are names that the command line asks for. -/
def run (inputs : List Input) (roots : List String) : Result Resolved := do
  search.run (← ask {} roots) [inputs.map (·.candidates true)]

/-- Follow a symbol to its definition: a file and a row in its symbols. None
if nothing defines it. -/
def follow (r : Resolved) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, at_ =>
    match r.files[at_.1]? with
    | some (.object o) => do
      let s ← o.symbols[at_.2]?
      if !s.isGlobal then return at_
      let d ← (r.table.find? s.name).bind (·.chosen)
      if (d.file,d.symbol) != at_ then r.follow fuel (d.file,d.symbol)
      else match s.weak with
        | some w => r.follow fuel (at_.1,w.fallback)
        | none => return at_
    | _ => some at_

/-- The definition of a symbol. Weak externals can only lead through each
name twice without going in circles. -/
def definition (r : Resolved) (file row : Nat) : Option (Nat × Nat) :=
  r.follow (2*r.table.globals.size+2) (file,row)

def named (r : Resolved) (name : String) : Option (Nat × Nat) :=
  ((r.table.find? name).bind (·.chosen)).bind fun d => r.definition d.file d.symbol

/-- Whether a section lost to another file. -/
def discarded (r : Resolved) (file : Nat) (o : ObjectFile) (n : Nat) : Bool :=
  match (o.sections[n]!.comdat).bind (·.leader) with
  | some k =>
    let s := o.symbols[k]!
    s.isGlobal && ((r.table.find? s.name).bind (·.chosen)).any fun d => d.file != file || d.symbol != k
  | none => false

end Resolved
end PeLink
