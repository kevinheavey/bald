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

/-- The number of files so far. The compiler can move a plain `s.chosen.order.size` behind the next load, which then copies the whole table of names. -/
@[noinline] def State.count (s : State) : Nat × State := (s.chosen.order.size,s)
theorem State.count_exact (s : State) : count s = (s.chosen.order.size,s) := rfl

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

/-- Whether an object has a strong reference that the library defines. A hidden or protected name has to come from the same output. -/
def needed (r : Resolved) (lib : SharedFile) : Bool :=
  (r.libraries.findIdx? (·.soname == lib.soname)).any fun l =>
    r.globals.any fun g => g.strong && g.visibility == 0 && match g.owner with
      | .shared n _ => n == l
      | _ => false

/-- Whether the command names the library without --as-needed. -/
def firm (inputs : List Input) (lib : SharedFile) : Bool :=
  inputs.any fun
    | .shared l asNeeded => l.soname == lib.soname && !asNeeded
    | _ => false

/-- What we do not link in LLD's mode, since GNU ld and our search treat it differently. No compiler makes such a file:
- A definition in a section that never enters the output (SHF_EXCLUDE). In LLD it counts, and a use of the name is an error.
- A weak definition of a name and a unique one (STB_GNU_UNIQUE). In LLD the first one counts, whichever it is. Copies in one section group do not meet.
- `__start_x` of a section that is not loaded. In LLD it has the value zero, or that of the first byte of the file. -/
def strange (r : Resolved) : Option String :=
  let all := r.files.toList.zipIdx.flatMap fun (f,n) => (f.symbols.toList.filter fun s => s.binding != 0 && s.location != .undefined).map (f,r.dropped[n]!,·)
  let excluded := all.find? fun (f,lost,s) => match s.location with
    | .inside n => !lost.contains n && f.loses lost s
    | _ => false
  let unique := all.filter fun (f,lost,s) => s.binding == 10 && !f.loses lost s
  let twice := if unique.isEmpty then none else
    let weak := HashSet.ofList <| all.flatMap fun (f,lost,s) => if s.binding == 2 && !f.loses lost s then definedNames s.name else []
    unique.find? fun (_,_,s) => (definedNames s.name).any weak.contains
  let limits := r.globals.toList.filterMap fun g => ((g.name.dropPrefix? "__start_").or (g.name.dropPrefix? "__stop_")).map fun s => (g.name,s.toString)
  let sections := if limits.isEmpty then [] else r.files.toList.flatMap fun f => f.sections.toList.filter fun d => identifier d.name
  let idle := limits.find? fun (_,s) => !sections.any (fun d => d.name == s && d.alloc) && sections.any fun d => d.name == s && d.flags &&& 0x80000000 == 0
  if let some (name,_) := idle then some s!"{name}: limit of a section that is not loaded" else
  match excluded,twice with
  | some (f,_,s),_ => some s!"{f.path}: definition of `{s.name}' in an excluded section"
  | _,some (f,_,s) => some s!"{f.path}: unique and weak definitions of `{s.name}'"
  | _,_ => none

/-- The last step of the search. -/
def close (q : Request) (r : Resolved) : Result (Resolved × Option Scripted.Source) :=
  match strange r with
  | some e => .error e
  | none => .ok (q.finish r)

theorem close_ok {q : Request} {r : Resolved} {out : Resolved × Option Scripted.Source} (ok : close q r = .ok out) : out = q.finish r := by
  unfold close at ok
  split at ok <;> cases ok
  rfl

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
  if kept.length == all.length then return ← close q first
  close q (q.collect (← pass q kept))

/-- One pass finds no name with two definitions, except as the same number. -/
def innocent (q : Request) (inputs : List Input) : Bool := match pass {q with multiple := true} inputs with
  | .ok c => c.harmless true
  | .error _ => true

/-- Neither pass does, whether or not the first one lets such definitions through. -/
def harmless (q : Request) (inputs : List Input) : Bool :=
  let flat := inputs.flatMap flatten
  let all := flat.map fun
    | .shared lib _ => .shared lib false
    | x => x
  innocent q all && [q,{q with multiple := true}].all fun p => match pass p all with
    | .ok a => innocent q (all.filter fun
      | .shared lib _ => needed (q.collect a) lib || firm flat lib
      | _ => true)
    | .error _ => true

/-! ## --wrap

LLD chooses the files by the names that they have. Only then it looks for the names that `--wrap` brings in, and at last it gives the references
their new names. So a member that defines `f` is loaded for a reference to `f`, although this one means `__wrap_f` in the end. -/

/-- Ask for a name after all files. A weak request loads nothing. -/
def ask (fuel : Nat) (s : State) (name : String) (weak : Bool) : Result State := do
  let table ← s.chosen.table.need [⟨name,0,!weak,!weak⟩]
  pull fuel {s with chosen := {s.chosen with table}} [name]

/-- The first library that defines the name or refers to it, even with a weak reference. -/
def State.mentioned (s : State) (name : String) : Option SharedSymbol :=
  s.chosen.libraries.findSome? fun l => l.symbols.find? fun x => (if x.defined then x.name else x.wanted) == name

/-- A file or an archive member has the name. -/
def State.knows (s : State) (name : String) : Bool :=
  (s.chosen.table.find? name).isSome || s.offers.contains name || (s.mentioned name).isSome

/-- Which names have a strong reference, for archives that are read later, and which of them an object or the command refers to. The strong reference
of a library gives way to a weak one of an object. -/
abbrev Waits := HashMap String (Bool × Bool)

def Waits.refer (w : Waits) (object : Bool) (s : CoreLink.Summary Claim) : Waits :=
  s.demands.foldl (init := w) fun w d => w.insert d.name <| match w[d.name]? with
    | none => (d.pulls,object)
    | some (strong,own) => if !object then (strong,own) else (own && strong || d.pulls,true)

/-- Add the files that came in since there were `before` of them. -/
def Waits.follow (q : Request) (w : Waits) (before : Nat) (s : State) : Waits :=
  (s.chosen.order.extract before s.chosen.order.size).foldl (init := w) fun w f => match f with
    | .object i => w.refer true (s.chosen.files[i]!.summary {})
    | .shared i => w.refer false (s.chosen.libraries[i]!.summary q.supplied)
    | .script => w

/-- The definition of the name in an object is weak, or there is none and the references of objects are weak. If they have none, the first library
with the name decides. -/
def State.weak (s : State) (w : Waits) (name : String) : Bool :=
  let claim : Option Claim := ((s.chosen.table.find? name).bind (·.chosen)).map (·.claim)
  match claim with
  | some (.regular weak) => weak
  | some (.common ..) | some .assigned => false
  | _ => match w[name]? with
    | some (strong,true) => !strong
    | _ => (s.mentioned name).any (·.binding == 2)

/-- What `--wrap name` looks for: `__wrap_name`, and `name` itself if a loaded object refers to `__real_name`. Those are weak like `name`.
LLD also loads members that nothing refers to in the end, for `name` and `__real_name`. Bald doesn't, and neither does this linker. If nothing knows the name, the option does nothing. `used` are the other names,
and whether `__wrap_name` is strong if nothing defines it. -/
def wrap (q : Request) (fuel : Nat) : State × Waits × List (String × Bool) → String → Result (State × Waits × List (String × Bool)) := fun (s,w,used) name => do
  if !s.knows name then return (s,w,used)
  let (before,s) := s.count
  let strong := !s.weak w name
  let s ← ask fuel s ("__wrap_" ++ name) !strong
  let w := w.follow q before s
  let (before,s) := s.count
  let s ← if (w["__real_" ++ name]?).any (·.2) then ask fuel s name (s.weak w name) else pure s
  return (s,w.follow q before s,used ++ [(name,strong)])

/-- Read the next file. A member of an archive is loaded at once for a name that waits. -/
def arrive (q : Request) (fuel : Nat) : State × Waits → Candidate → Result (State × Waits) := fun (s,w) x => do
  let enters := match x with
    | .object _ always _ => always || x.listed.any fun name => ((s.chosen.table.find? name).bind (·.chosen)).isNone && (w[name]?).any (·.1)
    | .shared .. => s.chosen.wants x
  if !enters then
    if x matches .shared .. then return (s,w)
    let n := s.members.size
    return ({s with members := s.members.push x, offers := x.listed.foldl (init := s.offers) fun m name => m.insertIfNew name n},w)
  let (before,s) := s.count
  let s ← pull fuel (← s.load x) (mentions x)
  return (s,w.follow q before s)

/-- The objects that LLD loads for a link with `--wrap` or with libraries, by their places among all objects of the inputs, and the names that it wraps, with
the binding of the new ones. A reference in an object can also have the new name from the start. -/
def wrapped (q : Request) (wraps : List String) (inputs : List Input) : Result (List Nat × List (String × Bool)) := do
  let q := {q with multiple := true}
  let tagged := (inputs.flatMap flatten).foldl (init := ((#[] : Array Candidate),0)) fun (out,n) x =>
    (x.pools q.supplied).flatten.foldl (init := (out,n)) fun (out,n) c => match c with
      | .object f always s => (out.push (.object {f with path := toString n} always s),n+1)
      -- Each library takes part here, also one that is left out in the end.
      | .shared lib _ s => (out.push (.shared lib true s),n)
  let files := tagged.1.toList
  let fuel := 1 + q.wanted.length + 3*wraps.length + (files.map fun x => x.summary.demands.size).sum
  let chosen ← q.begin_
  let table ← chosen.table.need q.firstNeeds
  let (s,w) ← files.foldlM (arrive q fuel) ({chosen := {chosen with table}},HashMap.ofList (q.early.map (·,(true,true))))
  let table ← s.chosen.table.need (q.wanted.map fun name => ⟨name,0,true,true⟩)
  let (before,s) := s.count
  let s ← pull fuel {s with chosen := {s.chosen with table}} q.wanted
  let w := q.wanted.foldl (·.insert · (true,true)) (w.follow q before s)
  let (s,w,used) ← wraps.eraseDups.foldlM (wrap q fuel) (s,w,[])
  return (s.chosen.files.toList.filterMap (·.path.toNat?),used.map fun (n,strong) => (n,strong || w["__wrap_" ++ n]? == some (true,true)))

/-- All objects of the inputs in order, each as an input that is always linked. An object that the command names itself stays one, and a member of an
archive becomes an archive with one member. -/
def single : Input → List Input
  | .object f => [.object f]
  | .archive members _ => members.toList.map fun f => .archive #[f] true
  | _ => []

/-! ## Tentative storage

LLD keeps it even if a library has a variable of the name with initial values, so the program and the library start with different values
(LLD #73693). Bald takes the variable of the library then, and so does this linker. -/

/-- Names whose tentative storage gives way to the first library that has them: a variable with initial values that is large enough. The storage
stays if a weak definition stands before it, if a file asks for any visibility, or if the version script spells the name out or hides it. -/
def displaced (v : LinkReference.Dynamic.VersionScript) (files : List ObjectFile) (libs : List SharedFile) : List String :=
  let commons := files.flatMap fun f => (f.symbols.toList.filter fun s => s.binding != 0 && s.location == .common).map (·.name)
  commons.eraseDups.filter fun n =>
    let mine := files.flatMap fun f => f.symbols.toList.filter fun s => s.binding != 0 &&
      (if s.location == .undefined then [referenceName s.name] else definedNames s.name).contains n
    let ruled := v.rules.any (·.pattern == .literal (letters n)) || (v.select (letters n) none).any (·.hidden)
    !ruled && mine.all (·.visibility == 0) && !(mine.find? (·.location != .undefined)).any (·.binding == 2) &&
      (libs.findSome? fun l => l.symbols.find? fun s => s.defined && !s.hidden && s.name == n).any fun s =>
        s.meets false == .replaces && mine.all fun m => m.location != .common || m.size ≤ s.size

/-- Mark the variables of libraries that take the place of tentative storage. Only the first library with a name counts. -/
def marked (v : LinkReference.Dynamic.VersionScript) (inputs : List Input) : List Input :=
  let libs := inputs.filterMap fun | .shared l _ => some l | _ => none
  let files := inputs.flatMap fun | .object f => [f] | .archive members _ => members.toList | _ => []
  let names := displaced v files libs
  if names.isEmpty then inputs else inputs.map fun
    | .shared l asNeeded => .shared {l with symbols := l.symbols.map fun s => {s with takes := !s.hidden && names.contains s.name}} asNeeded
    | x => x

/-- There is a library. -/
def libraries (x : Input) : Bool := (flatten x).any (· matches .shared ..)

/-- The chosen objects in LLD's order, and the libraries. -/
def picked (chosen : List Nat) (inputs : List Input) : List Input :=
  let files := inputs.flatMap flatten
  let objects := files.flatMap single
  chosen.filterMap (objects[·]?) ++ files.filter (· matches .shared ..)

end SystemLink.Lazy
