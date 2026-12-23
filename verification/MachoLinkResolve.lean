import MachoLinkView
import MachoLinkOptions
import CoreLinkTable
import CoreLinkSearch

/-! Choose the files that take part and one definition for each global name.
The core keeps the table and searches the archives. This module says what
Mach-O symbols offer, and what a name means that only a library defines. -/
namespace MachoLink
open CoreLink
open Std

/-- N_WEAK_REF, N_WEAK_DEF, N_NO_DEAD_STRIP and N_SYMBOL_RESOLVER. -/
def Symbol.weakReference (s : Symbol) : Bool := s.desc &&& 0x40 != 0
def Symbol.weak (s : Symbol) : Bool := s.desc &&& 0x80 != 0
def Symbol.kept (s : Symbol) : Bool := s.desc &&& 0x20 != 0
def Symbol.resolver (s : Symbol) : Bool := !(s.location matches .undefined) && s.desc &&& 0x100 != 0

/-- N_WEAK_DEF and N_WEAK_REF together: every user has its own copy, so
the linker may hide it. -/
def Symbol.automatic (s : Symbol) : Bool := s.weak && s.weakReference

/-- What competes for a name. -/
structure Claim where
  /-- The size and alignment of tentative storage. -/
  common : Option (Nat × Nat) := none
  weak : Bool := false
  /-- No other image can see it. -/
  hidden : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- The alignment that a file left to the linker, as ld64 chooses it. -/
def commonAlign (size align : Nat) : Nat :=
  if align != 0 then align
  else ((List.range 15).find? fun k => decide (size ≤ 2^k)).elim (2^15) (2^·)

/-- A definition beats tentative storage and a strong definition beats a
weak one. Of two alike, tentative ones become the larger and the first weak one
stands. It stays hidden only if both are. -/
def Claim.join : Join Claim := fun name old new =>
  match old.common, new.common with
  | some (n,a), some (m,b) =>
    let hidden := old.hidden && new.hidden
    .ok (n < m,{ old with common := some (max n m,max a b), hidden })
  | some _, none => .ok (true,new)
  | none, some _ => .ok (false,old)
  | none, none =>
    match old.weak, new.weak with
    | false, false => .error s!"duplicate symbol {name}"
    | true, false => .ok (true,new)
    | false, true => .ok (false,old)
    | true, true => .ok (false,{ old with hidden := old.hidden && new.hidden })

def Symbol.claim (s : Symbol) : Option Claim :=
  if !s.external then none else
  match s.location with
  | .undefined | .alias _ => none
  | .common size align => some { common := some (size,commonAlign size align), hidden := s.hidden }
  | .absolute | .inside _ => some { weak := s.weak, hidden := s.hidden || s.automatic }

def ObjectFile.summary (f : ObjectFile) : Summary Claim where
  path := f.path
  offers := (f.symbols.mapIdx fun i s => s.claim.map fun c => ⟨s.name,i,c⟩).filterMap id
  demands := (f.symbols.mapIdx fun i s =>
    if s.external && s.location matches .undefined then some ⟨s.name,i,true,!s.weakReference⟩ else none).filterMap id

/-- What only a library or a program that loads this image can say. -/
structure Provider where
  origin : Origin
  /-- The definition is weak, so dyld shares one among all images. -/
  weak : Bool := false
  threadLocal : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- Names from the libraries, each from the first that has it. `position`
counts the inputs, since an archive between two libraries comes before the second. -/
structure Offered where
  provider : Provider
  position : Nat
  deriving Repr, Inhabited

/-- An object, or a member of an archive. -/
structure Candidate where
  path : String
  file : Result ObjectFile
  summary : Summary Claim
  always : Bool
  position : Nat

def Candidate.new (path : String) (file : Result ObjectFile) (always : Bool) (position : Nat) : Candidate :=
  ⟨path,file,match file with | .ok f => f.summary | .error _ => ⟨path,#[],#[]⟩,always,position⟩

structure Resolved where
  table : CoreLink.Table Claim := {}
  files : Array ObjectFile := #[]
  offered : HashMap String Offered := {}
  /-- dyld may look for any missing name in every image. -/
  lookup : Bool := false
  dynamic : List String := []
  deriving Inhabited

namespace Resolved

/-- A member supplies a name that is still missing, unless a library that
comes earlier has it. A member that cannot be read supplies nothing. -/
def wants (r : Resolved) (c : Candidate) : Bool :=
  c.always || c.summary.offers.any fun o =>
    (r.table.find? o.name).any Global.missing && !(r.offered[o.name]?).any fun x => decide (x.position < c.position)

def load (r : Resolved) (c : Candidate) : Result Resolved := do
  let f ← c.file
  return { r with table := ← r.table.add Claim.join c.summary, files := r.files.push f }

def search : Search Resolved Candidate := ⟨wants,load⟩

/-- Resolve everything as one group: Apple's linkers go back to earlier
archives. `roots` are names that the command line asks for. -/
def run (start : Resolved) (pools : List (List Candidate)) (roots : List String) : Result Resolved := do
  let table ← start.table.need (roots.map fun name => ⟨name,0,true,true⟩)
  search.run { start with table } [pools]

end Resolved

/-- What a symbol of some file means to the whole link. -/
inductive Referent where
  | global (name : String)
  | own (file symbol : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Where a symbol is. -/
inductive Home where
  /-- An address in a section of an object. -/
  | inside (file section_ address : Nat)
  | common (name : String)
  | absolute (value : Nat)
  /-- The Mach header. -/
  | header
  | outside (provider : Provider)
  | missing
  deriving DecidableEq, Repr, Inhabited

/-- Names that the linker defines, for the address of the image. -/
def headerNames : List String := ["__mh_execute_header","__mh_dylib_header","__mh_bundle_header","___dso_handle"]

namespace Resolved

def referent (r : Resolved) (file symbol : Nat) : Referent :=
  match (r.files[file]?).bind (·.symbols[symbol]?) with
  | some s => if s.external then .global s.name else .own file symbol
  | none => .own file symbol

def symbolHome (file : Nat) (s : Symbol) : Home :=
  match s.location with
  | .inside k => .inside file k s.value
  | .absolute => .absolute s.value
  | .common .. => .common s.name
  | .undefined | .alias _ => .missing

def chosen (r : Resolved) (name : String) : Option (Choice Claim) := (r.table.find? name).bind (·.chosen)

def home (r : Resolved) : Referent → Home
  | .own file symbol =>
    match (r.files[file]?).bind (·.symbols[symbol]?) with
    | some s => symbolHome file s
    | none => .missing
  | .global name =>
    match r.chosen name with
    | some c =>
      match (r.files[c.file]?).bind (·.symbols[c.symbol]?) with
      | some s => symbolHome c.file s
      | none => .missing
    | none =>
      if headerNames.contains name then .header
      else match r.offered[name]? with
        | some o => .outside o.provider
        | none => if r.lookup || r.dynamic.contains name then .outside ⟨.flat,false,false⟩ else .missing

/-- Each choice in the table is a definition of that name. -/
def Honest (r : Resolved) (g : Global Claim) : Prop :=
  match g.chosen with
  | none => True
  | some c => ∃ s, (r.files[c.file]?).bind (·.symbols[c.symbol]?) = some s ∧ s.name = g.name ∧ s.external = true ∧
      s.claim.isSome = true

end Resolved
end MachoLink
