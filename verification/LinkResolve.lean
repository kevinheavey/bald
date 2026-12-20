import Std

/-!
Ordinary ELF names, regular files followed by one indexed archive.
Keys and sections denote interned names and globally distinct section IDs.
See clanker-docs/link-resolve.md for the correspondence to Bald.
-/

namespace LinkResolve

structure Defn where
  key : Nat
  sectionId : Nat
  value : Nat
  weak : Bool
  size : Nat
  kind : Nat
  /-- Raw COMMON declarations carry a name and use value for alignment.
  After allocation the winner is an ordinary object at offset zero. -/
  common : Option (List Nat)
  deriving Repr, DecidableEq

structure Ref where
  key : Nat
  weak : Bool
  deriving Repr, DecidableEq

structure Group where
  signature : Nat
  sections : List Nat
  deriving Repr, DecidableEq

structure Object where
  groups : List Group
  defs : List Defn
  refs : List Ref
  /-- Input position distinguishes even files with identical declarations.
  Synthetic command-line definitions have no file slot. -/
  fileSlot : Option Nat
  deriving Repr, DecidableEq

structure Input where
  regular : List Object
  archive : List Object
  deriving Repr, DecidableEq

/-! ## Demand and extraction

A weak reference alone does not pull an archive member. Either kind of
definition can answer a strong reference. A pull appends all the member's
references, and can also satisfy other pending requests.
-/

def provides (key : Nat) (o : Object) : Bool :=
  o.defs.any (fun d => d.key == key)

def pending (live pool : List Object) (r : Ref) : Bool :=
  !r.weak && !(live.any (provides r.key)) && pool.any (provides r.key)

def request (live pool : List Object) : Option Ref :=
  (live.flatMap Object.refs).find? (pending live pool)

def next (live pool : List Object) : Option Object :=
  (request live pool).bind fun r => pool.find? (provides r.key)

def drain : Nat → List Object → List Object → List Object
  | 0, live, _ => live
  | n + 1, live, pool =>
    match next live pool with
    | none => live
    | some o => drain n (live ++ [o]) (pool.erase o)

def select (i : Input) : List Object :=
  drain i.archive.length i.regular i.archive

/-! ## Whole-group elimination after extraction -/

def losers : List Nat → List Group → List Nat
  | _, [] => []
  | seen, g :: rest =>
    if g.signature ∈ seen then g.sections ++ losers seen rest
    else losers (g.signature :: seen) rest

def discarded (i : Input) : List Nat :=
  losers [] ((select i).flatMap Object.groups)

def unmasked (i : Input) : List Defn :=
  let mask := discarded i
  ((select i).flatMap Object.defs).filter fun d => !(mask.contains d.sectionId)

/-- Tentative definitions provide a name during lazy extraction.
After group selection, merge requests for each name unless a strong
definition supersedes them. A weak definition loses to allocated storage. -/
structure Common where
  key : Nat
  name : List Nat
  size : Nat
  alignment : Nat
  deriving Repr, DecidableEq

def Common.defn (c : Common) : Defn :=
  ⟨c.key, c.key * 65536 + 0xfff2, 0, false, c.size, 1, none⟩

def ordinaryDefs (ds : List Defn) := ds.filter fun d => d.common.isNone

def requests (ds : List Defn) (k : Nat) :=
  ds.filter fun d => d.common.isSome && d.key == k

def aggregate (ds : List Defn) (k : Nat) (name : List Nat) : Common :=
  let rs := requests ds k
  ⟨k,name,(rs.map Defn.size).foldl max 0,(rs.map Defn.value).foldl max 0⟩

def allocations (ds : List Defn) :=
  let names := (ds.filterMap fun d => d.common.map (d.key, ·)).eraseDups
  let needed := names.filter fun (k,_) => !(ordinaryDefs ds).any fun d => !d.weak && d.key == k
  needed.map fun (k,name) => aggregate ds k name

def normalizeDefs (ds : List Defn) := ordinaryDefs ds ++ (allocations ds).map Common.defn

def surviving (i : Input) := normalizeDefs (unmasked i)

def candidates (i : Input) (k : Nat) : List Defn :=
  (surviving i).filter fun d => d.key == k

/-! ## Ordinary default-visible definitions in effective load order

The previous winner survives a duplicate strong definition even though
the collision makes this strict link invalid. Weak ties keep the first.
-/

structure Binding where
  winner : Option Defn
  collision : Bool
  deriving Repr, DecidableEq

def bind (s : Binding) (d : Defn) : Binding :=
  match s.winner with
  | none => ⟨some d, s.collision⟩
  | some old =>
    if d.weak then s
    else if old.weak then ⟨some d, s.collision⟩
    else ⟨some old, true⟩

def resolve (ds : List Defn) : Binding :=
  ds.foldl bind ⟨none, false⟩

def lookup (i : Input) (k : Nat) : Option Defn :=
  (resolve (candidates i k)).winner

def address (i : Input) (k : Nat) : Nat :=
  ((lookup i k).map Defn.value).getD 0

def valid (i : Input) : Bool :=
  (surviving i).all (fun d => !(resolve (candidates i d.key)).collision) &&
    ((select i).flatMap Object.refs).all (fun r => r.weak || (lookup i r.key).isSome)

end LinkResolve
