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

private def flatten : Input → List Input
  | .group items => flattenAll items
  | x => [x]
where flattenAll : List Input → List Input
  | [] => []
  | x::xs => flatten x ++ flattenAll xs

private def _root_.SystemLink.Candidate.summary : Candidate → CoreLink.Summary Claim
  | .object _ _ s | .shared _ _ s => s

/-- Names that the file refers to. -/
private def mentions (x : Candidate) : List String := x.summary.demands.toList.map (·.name)

/-- Take the offers for missing names, and at once those for the names
that each new member mentions. -/
private def pull : Nat → State → List String → Result State
  | 0, s, _ | _, s, [] => .ok s
  | fuel+1, s, name::names =>
    match if (s.chosen.table.find? name).any Global.missing then s.offers[name]? else none with
    | none => pull fuel s names
    | some i => if s.taken.contains i then pull fuel s names else do
      let some x := s.members[i]? | throw "no such archive member"
      let s := {s with chosen := ← s.chosen.load x, taken := s.taken.insert i}
      pull fuel s (mentions x ++ names)

private def add (fuel : Nat) (s : State) (x : Candidate) : Result State := do
  if s.chosen.wants x then
    return ← pull fuel {s with chosen := ← s.chosen.load x} (mentions x)
  if x matches .shared .. then return s
  let offers := x.summary.offers.foldl (init := s.offers) fun m o => m.insertIfNew o.name s.members.size
  return {s with members := s.members.push x, offers}

private def pass (inputs : List Input) (roots : List String) (multiple : Bool) : Result Choosing := do
  let files := inputs.flatMap fun x => x.pools.flatten
  let fuel := 1 + roots.length + (files.map fun x => x.summary.demands.size).sum
  let s ← files.foldlM (add fuel) {chosen := {multiple}}
  -- Unlike GNU ld, look for the entry point after reading everything.
  let table ← s.chosen.table.need (roots.map fun name => ⟨name,0,true,true⟩)
  return (← pull fuel {s with chosen := {s.chosen with table}} roots).chosen

/-- Whether an object has a strong reference that the library defines. -/
private def needed (r : Resolved) (lib : SharedFile) : Bool :=
  (r.libraries.findIdx? (·.soname == lib.soname)).any fun l =>
    r.globals.any fun g => g.strong && match g.owner with
      | .shared n _ => n == l
      | _ => false

def run (inputs : List Input) (roots : List String) (multiple := false) : Result Resolved := do
  let inputs := inputs.flatMap flatten
  let all := inputs.map fun
    | .shared lib _ => .shared lib false
    | x => x
  let first := collect (← pass all roots multiple) roots
  let kept := all.filter fun
    | .shared lib _ => needed first lib || inputs.any fun
      | .shared l asNeeded => l.soname == lib.soname && !asNeeded
      | _ => false
    | _ => true
  -- Weak references to an unneeded library find nothing.
  if kept.length == all.length then return first.finish
  return (collect (← pass kept roots multiple) roots).finish

end SystemLink.Lazy
