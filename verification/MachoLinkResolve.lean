import MachoLinkView
import MachoLinkOptions
import CoreLinkWalk

/-! Choose the files that take part and one definition for each global name.
The core keeps the table and loads archive members when names ask for them. This module says what
Mach-O symbols offer, and what a name means that only a library defines. -/
namespace MachoLink
open CoreLink
open Std

/-- N_WEAK_REF, N_WEAK_DEF and N_NO_DEAD_STRIP. -/
def Symbol.weakReference (s : Symbol) : Bool := s.desc &&& 0x40 != 0
def Symbol.weak (s : Symbol) : Bool := s.desc &&& 0x80 != 0
def Symbol.kept (s : Symbol) : Bool := s.desc &&& 0x20 != 0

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
  /-- Of the largest tentative definitions, only some are hidden. Apple's linker follows the first of them, LLD and Bald the last. -/
  mixed : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- The alignment that a file left to the linker, as ld64 chooses it. -/
def commonAlign (size align : Nat) : Nat :=
  if align != 0 then align
  else ((List.range 15).find? fun k => decide (size ≤ 2^k)).elim (2^15) (2^·)

/-- A definition beats tentative storage and a strong definition beats a
weak one. Of two alike, tentative ones become the larger and the first weak one
stands. A weak one stays hidden only if both are. A tentative one is as hidden as the larger, or as either if they have one size. -/
def Claim.join : Join Claim := fun name old new =>
  match old.common, new.common with
  | some (n,a), some (m,b) =>
    let common := some (max n m,max a b)
    .ok (n < m,if n < m then { new with common } else if m < n then { old with common } else
      { old with common, hidden := old.hidden || new.hidden, mixed := old.mixed || new.mixed || old.hidden != new.hidden })
  | some _, none => .ok (true,new)
  | none, some _ => .ok (false,old)
  | none, none =>
    match old.weak, new.weak with
    | false, false => .error s!"duplicate symbol {name}"
    | true, false => .ok (true,new)
    | false, true => .ok (false,old)
    | true, true => .ok (false,{ old with hidden := old.hidden && new.hidden })

/-- The same, but the first of two strong definitions stands, where `Claim.join` fails. -/
def Claim.first : Join Claim := fun name old new =>
  match Claim.join name old new with
  | .ok x => .ok x
  | .error _ => .ok (false,old)

def Symbol.claim (s : Symbol) : Option Claim :=
  if !s.external then none else
  match s.location with
  | .undefined => none
  -- A strong definition of the name, although it is somewhere else. LLD differs (`Job.yields`).
  | .alias _ => some { hidden := s.hidden }
  | .common size align => some { common := some (size,commonAlign size align), hidden := s.hidden }
  | .absolute | .inside _ => some { weak := s.weak, hidden := s.hidden || s.automatic }

def ObjectFile.summary (f : ObjectFile) : Summary Claim where
  path := f.path
  offers := (f.symbols.mapIdx fun i s => s.claim.map fun c => ⟨s.name,i,c⟩).filterMap id
  demands := (f.symbols.mapIdx fun i s =>
    match s.location with
    | .undefined => if s.external then some ⟨s.name,i,true,!s.weakReference⟩ else none
    | .alias target => some ⟨target,i,true,true⟩
    | _ => none).filterMap id

/-- What only a library or a program that loads this image can say. -/
structure Provider where
  origin : Origin
  /-- The definition is weak, so dyld shares one among all images. -/
  weak : Bool := false
  threadLocal : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- Where linkers for macOS differ on what a command selects. This linker follows LLD in each. -/
structure Rules where
  /-- The first of several strong definitions stands. Without this they are an error. -/
  lax : Bool := false
  /-- Apple's linker loads archive members for names that have only tentative storage, if they define them as data. -/
  overrides : Bool := false
  /-- Contents and initializers are in the order of the command, and not in that of loading. -/
  byPlace : Bool := false
  /-- Names that `-alias` renames are looked up before the files are read. -/
  aliasFirst : Bool := false
  /-- An alias in an object is a strong definition, as for Apple's linkers. Without this it is as weak as its target and comes after all other definitions, as for LLD. -/
  aliasStrong : Bool := false
  /-- Public libraries that others only pass on are searched after the whole command line. -/
  passedLast : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Names from the libraries, each from the first that has it. `position`
counts the requests, since an archive between two libraries comes before the second. -/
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
  /-- In the order of the command. -/
  place : Nat := 0

def Candidate.new (path : String) (file : Result ObjectFile) (always : Bool) (position : Nat) : Candidate :=
  { path, file, summary := match file with | .ok f => f.summary | .error _ => ⟨path,#[],#[]⟩, always, position }

structure Resolved where
  table : CoreLink.Table Claim := {}
  files : Array ObjectFile := #[]
  offered : HashMap String Offered := {}
  /-- dyld may look for any missing name in every image. -/
  lookup : Bool := false
  dynamic : List String := []
  /-- The file that `MachoLinkObjc` made, if any. -/
  made : Option Nat := none
  deriving Inhabited

namespace Resolved

/-- Number the files in the order of `order`, which has each number once. -/
def reorder (r : Resolved) (order : Array Nat) : Resolved :=
  let rank := order.zipIdx.foldl (fun (a : Array Nat) (old,new) => a.setIfInBounds old new) (Array.replicate r.files.size 0)
  { r with
    files := order.filterMap (r.files[·]?)
    table := { r.table with
      files := order.filterMap (r.table.files[·]?)
      globals := r.table.globals.map fun g =>
        { g with chosen := g.chosen.map fun c => { c with file := rank.getD c.file c.file } } } }

end Resolved

/-- A piece of work. One reference can load a member in the middle of a file,
so each symbol is a piece. -/
inductive Task where
  /-- Read a file and enter its definitions. -/
  | start (c : Candidate)
  /-- A reference by the file that is being read, or by the command line. -/
  | need (d : Demand)
  | finish
  /-- An archive member defines a name. -/
  | offer (name : String) (member position : Nat)

def Candidate.tasks (c : Candidate) : List Task :=
  .start c :: c.summary.demands.toList.map .need ++ [.finish]

structure Choosing where
  resolved : Resolved
  suppliers : Suppliers := {}
  /-- Files that are being read, innermost first. -/
  reading : List Nat := []
  /-- The others, in the order in which reading them ended. LLD puts their contents
  in this order, so a member comes before the file that asked for it. -/
  done : Array Nat := #[]
  /-- Of each file in `resolved`. -/
  places : Array Nat := #[]
  /-- Two strong definitions of a name are no error. -/
  lax : Bool := false

namespace Choosing

/-- Whether a library that comes earlier has the name. A weak definition in
a library gives way to any archive member. -/
def provided (c : Choosing) (name : String) (position : Nat) : Bool :=
  (c.resolved.offered[name]?).any fun x => !x.provider.weak && decide (x.position < position)

def step (c : Choosing) : Task → Result (Choosing × List Nat)
  | .start x => do
    let f ← x.file
    let r := c.resolved
    let table ← r.table.add (if c.lax then Claim.first else Claim.join) { x.summary with demands := #[] }
    return ({ c with resolved := { r with table, files := r.files.push f }, places := c.places.push x.place, reading := r.files.size :: c.reading },[])
  | .need d => do
    let table ← c.resolved.table.need [d]
    return ({ c with resolved := { c.resolved with table } },table.supplier c.suppliers d.name)
  | .finish =>
    match c.reading with
    | [] => .error "no file is being read"
    | f::outer => .ok ({ c with reading := outer, done := c.done.push f },[])
  | .offer name member position =>
    if c.provided name position then .ok (c,[]) else
    let (suppliers,asked) := c.resolved.table.offer c.suppliers [(name,member)]
    .ok ({ c with suppliers },asked)

def walk : Walk Choosing Task := ⟨step,true⟩

end Choosing

/-- Whether a file has data under a name, and not code or only tentative storage. -/
def ObjectFile.isData (f : ObjectFile) (name : String) : Bool :=
  f.symbols.any fun s => s.external && s.name == name && match s.location with
    | .inside k => (f.sections[k]?).any (·.flags &&& 0x80000400 == 0)
    | _ => false

/-- The members that hold data for names with only tentative storage so far. In each archive only the first one that has the name counts. -/
def Choosing.better (c : Choosing) (pool : Pool Task) : List Nat := Id.run do
  let mut wanted := HashSet.ofList ((c.resolved.table.globals.toList.filter fun g => (g.chosen.bind (·.claim.common)).isSome).map (·.name))
  let mut asked : HashSet (Nat × String) := {}
  let mut out := []
  if wanted.isEmpty then return []
  for i in [0:pool.size] do
    let some (.start x :: _) := pool.work? i | continue
    let names := (x.summary.offers.toList.map (·.name)).filter fun n => wanted.contains n && !asked.contains (x.position,n)
    asked := names.foldl (fun s n => s.insert (x.position,n)) asked
    let .ok f := x.file | continue
    if names.any f.isData then
      wanted := f.symbols.foldl (fun s y => if y.external && y.location matches .inside _ then s.erase y.name else s) wanted
      out := i :: out
  return out.reverse

/-- Load such members and what they need, until there are no more. -/
def Choosing.improve : Nat → Choosing → Pool Task → Result Choosing
  | 0, c, _ => .ok c
  | fuel+1, c, pool =>
    match c.better pool with
    | [] => .ok c
    | more => do
      let (pool,work) := pool.take more
      let (c,pool) ← Choosing.walk.run c pool work
      improve fuel c pool

def Choosing.finish (c : Choosing) (rules : Rules) (pool : Pool Task) : Result Choosing :=
  if rules.overrides then c.improve (pool.size+1) pool else .ok c

/-- The order of the files in the output. -/
def Choosing.order (c : Choosing) (byPlace : Bool) : Array Nat :=
  if byPlace then c.done.toList.mergeSort (fun f g => c.places.getD f 0 ≤ c.places.getD g 0) |>.toArray else c.done

/-- Read all files, going back to earlier archives as Apple's linkers do. `roots` are
names that the command line asks for, which comes first. A member that cannot
be read supplies nothing. -/
def Resolved.run (start : Resolved) (pools : List (List Candidate)) (roots : List String) (rules : Rules := {}) : Result Resolved := do
  let all := pools.flatten.zipIdx.map fun (c,place) => { c with place }
  let (pool,work) := all.foldl (init := (#[],[])) fun (pool,work) c =>
    if c.always then (pool,c.tasks :: work)
    else (pool.push (some c.tasks),(c.summary.offers.toList.map fun o => .offer o.name pool.size c.position) :: work)
  let names := roots.map fun name => .need ⟨name,0,true,true⟩
  let (c,pool) ← Choosing.walk.run { resolved := start, lax := rules.lax } pool (names ++ work.reverse.flatten)
  let c ← c.finish rules pool
  return c.resolved.reorder (c.order rules.byPlace)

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

def chosen (r : Resolved) (name : String) : Option (Choice Claim) := (r.table.find? name).bind (·.chosen)

/-- What a name is an alias of. -/
def aliased (r : Resolved) (name : String) : Option String := do
  let c ← r.chosen name
  match (← (← r.files[c.file]?).symbols[c.symbol]?).location with
  | .alias target => some target
  | _ => none

private def followFrom (r : Resolved) : Nat → String → String
  | 0, name => name
  | fuel+1, name => match r.aliased name with
    | some target => followFrom r fuel target
    | none => name

/-- The name at the end of a chain of aliases. No other name is ever
bound, so that an alias and its target have the same stub, cell and address.
Aliases of each other lead to one of them, which has no address. -/
def follow (r : Resolved) (name : String) : String := followFrom r r.table.globals.size name

def named (r : Resolved) (name : String) : Referent := .global (r.follow name)

/-- The files that the linker did not make. -/
def given (r : Resolved) : List ObjectFile :=
  (r.files.toList.zipIdx.filter fun (_,i) => r.made != some i).map (·.1)

def referent (r : Resolved) (file symbol : Nat) : Referent :=
  match (r.files[file]?).bind (·.symbols[symbol]?) with
  | some s => match s.location with
    | .alias target => r.named target
    | _ => if s.external then r.named s.name else .own file symbol
  | none => .own file symbol

def symbolHome (file : Nat) (s : Symbol) : Home :=
  match s.location with
  | .inside k => .inside file k s.value
  | .absolute => .absolute s.value
  | .common .. => .common s.name
  | .undefined | .alias _ => .missing

/-- For a name that is not an alias. `named` finds the one that an alias stands for. -/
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

/-- An alias means the same as its target, in every file. -/
def Follows (r : Resolved) (g : Global Claim) : Prop := ∀ target ∈ r.aliased g.name, r.named g.name = r.named target

instance (r : Resolved) (g : Global Claim) : Decidable (r.Follows g) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- Each choice in the table is a definition of that name. -/
def Honest (r : Resolved) (g : Global Claim) : Prop :=
  match g.chosen with
  | none => True
  | some c => ∃ s, (r.files[c.file]?).bind (·.symbols[c.symbol]?) = some s ∧ s.name = g.name ∧ s.external = true ∧
      s.claim.isSome = true

instance (r : Resolved) (g : Global Claim) : Decidable (r.Honest g) := by unfold Honest; split <;> infer_instance

end Resolved
end MachoLink
