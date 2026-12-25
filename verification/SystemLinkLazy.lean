import SystemLinkResolve

/-! The order in which LLD searches archives. An archive offers its
members when it is read, and the first offer of each name stands.
Either an earlier or a later strong reference takes the member at once.
Groups make no difference. An --as-needed library stays if anything in
the program needs it, even an object that comes first. -/
namespace SystemLink.Lazy
open Std Resolved
open CoreLink (Global Table)

structure State where
  chosen : Choosing := {}
  members : Array Candidate := #[]
  taken : HashSet Nat := {}
  /-- The first member that offers each name. -/
  offers : HashMap String Nat := {}

/-- Take the choices out, so that they can change in place. -/
@[noinline] def State.split (s : State) : Choosing × State := (s.chosen,{s with chosen := {}})
theorem State.split_exact (s : State) : split s = (s.chosen,{s with chosen := {}}) := rfl

/-- The same for the offers, which would be copied for each member of an archive. -/
@[noinline] def State.release (s : State) : HashMap String Nat × State := (s.offers,{s with offers := {}})
theorem State.release_exact (s : State) : release s = (s.offers,{s with offers := {}}) := rfl

def State.load (s : State) (x : Candidate) : Result State := do
  let (chosen,s) := s.split
  return {s with chosen := ← chosen.load x}

/-- What the index of an archive lists. It has `x@@V` only under the name `x`. -/
def _root_.SystemLink.Candidate.listed : Candidate → List String
  | .object f _ s => (s.offers.toList.filter fun o => (definedNames f.symbols[o.symbol]!.name).head? == some o.name).map (·.name)
  | .shared .. => []

/-- Whether a file enters the link when it is read. -/
def State.wants (s : State) (x : Candidate) : Bool :=
  match x with
  | .object _ always _ => always || x.listed.any fun name => (s.chosen.table.find? name).any Global.missing
  | .shared .. => s.chosen.wants x

def flatten : Input → List Input
  | .group items => flattenAll items
  | x => [x]
where flattenAll : List Input → List Input
  | [] => []
  | x::xs => flatten x ++ flattenAll xs

def _root_.SystemLink.Candidate.summary : Candidate → CoreLink.Summary Claim
  | .object _ _ s | .shared _ _ s => s

/-- Names that the file needs. A weak reference takes no member, not even for a name that an earlier file needs, which has its turn later. -/
def mentions (x : Candidate) : List String := (x.summary.demands.toList.filter (·.pulls)).map (·.name)

/-- The member to load for a name: the first that offers it, if the name is
missing and the member is not in the link yet. -/
def State.offer (s : State) (name : String) : Option (Nat × Candidate) :=
  if !(s.chosen.table.find? name).any Global.missing then none else
    match s.offers[name]? with
    | none => none
    | some i => if s.taken.contains i then none else (s.members[i]?).map (i,·)

/-- Take the offers for missing names, and at once those for the names
that each new member mentions. -/
def pull : Nat → State → List String → Result State
  | 0, s, _ | _, s, [] => .ok s
  | fuel+1, s, name::names =>
    match s.offer name with
    | none => pull fuel s names
    | some (i,x) => do
      let s ← s.load x
      pull fuel {s with taken := s.taken.insert i} (mentions x ++ names)

def add (fuel : Nat) (s : State) (x : Candidate) : Result State := do
  if s.wants x then
    return ← pull fuel (← s.load x) (mentions x)
  if x matches .shared .. then return s
  let n := s.members.size
  let (offers,s) := s.release
  return {s with members := s.members.push x, offers := x.listed.foldl (init := offers) fun m name => m.insertIfNew name n}

/-- What the command asks for before the first file. -/
def _root_.SystemLink.Request.firstNeeds (q : Request) : List CoreLink.Demand := (q.wanted.filter q.early.contains).map fun name => ⟨name,0,true,true⟩

def pass (q : Request) (inputs : List Input) : Result Choosing := do
  let roots := q.wanted
  let files := inputs.flatMap fun x => (x.pools q.supplied).flatten
  let fuel := 1 + roots.length + (files.map fun x => x.summary.demands.size).sum
  let chosen ← q.begin_
  -- The names of `-u` count before the first file.
  let table ← chosen.table.need q.firstNeeds
  let s ← files.foldlM (add fuel) {chosen := {chosen with table}}
  -- Unlike GNU ld, look for the entry point and the names behind `--defsym` after reading everything.
  let table ← s.chosen.table.need (roots.map fun name => ⟨name,0,true,true⟩)
  return (← pull fuel {s with chosen := {s.chosen with table}} roots).chosen

/-- Whether an object has a strong reference that the library defines. -/
def needed (r : Resolved) (lib : SharedFile) : Bool :=
  (r.libraries.findIdx? (·.soname == lib.soname)).any fun l =>
    r.globals.any fun g => g.strong && match g.owner with
      | .shared n _ => n == l
      | _ => false

/-- Whether the command names the library without --as-needed. -/
def firm (inputs : List Input) (lib : SharedFile) : Bool :=
  inputs.any fun
    | .shared l asNeeded => l.soname == lib.soname && !asNeeded
    | _ => false

def run (q : Request) (inputs : List Input) : Result (Resolved × Option Scripted.Source) := do
  let inputs := inputs.flatMap flatten
  let all := inputs.map fun
    | .shared lib _ => .shared lib false
    | x => x
  let first := q.collect (← pass q all)
  let kept := all.filter fun
    | .shared lib _ => needed first lib || firm inputs lib
    | _ => true
  -- Weak references to an unneeded library find nothing.
  if kept.length == all.length then return q.finish first
  return q.finish (q.collect (← pass q kept))

end SystemLink.Lazy
