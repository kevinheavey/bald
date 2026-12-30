import CoreLinkResult
import Std.Data.HashSet

/-! What a DLL exports if several requests name one export: options, definition files and the directives of objects. The claim about
whole links and the Lean linker share these rules, which are those of LLD 23 and GNU ld. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Link
open CoreLink

/-- What merging looks at. -/
structure Wish where
  name : String
  /-- A symbol, or what another DLL exports. -/
  target : String
  forward : Bool := false
  ordinal : Option Nat := none
  nameless : Bool := false
  /-- What else it says, such as `data`. -/
  marks : List String := []
  /-- It comes from an object. -/
  directive : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The requests that count, and the targets of others, which have to be defined all the same. -/
structure Merged (α : Type) where
  chosen : List α := []
  dropped : List String := []

variable {α : Type} (view : α → Wish)

/-- Whether a later request for a name counts instead of an earlier one. A name in another DLL replaces a symbol, as Microsoft's linker has it,
and the command line replaces what an object says of the same symbol. A request that says the same again changes nothing, not even who asked. -/
def Wish.beats (r p : Wish) : Bool :=
  r.forward && !p.forward || p.target == r.target && p.directive && !r.directive && {p with directive := false} != r

/-- One more request, in the order of `lld-link`. -/
def Merged.add (m : Merged α) (a : α) : Merged α :=
  let r := view a
  match m.chosen.find? fun b => (view b).name == r.name with
  | none => {m with chosen := m.chosen ++ [a]}
  | some b =>
    if r.beats (view b) then {m with chosen := m.chosen.map fun c => if (view c).name == r.name then a else c}
    else if (view b).target != r.target && !r.forward then {m with dropped := m.dropped ++ [r.target]}
    else m

/-- LLD and Microsoft's linker look at the objects first. `own` says that a request is not only one of an object. -/
def mergeWindows (own : α → α) (all : List α) : Merged α :=
  let (directives,others) := all.partition fun a => (view a).directive
  let m := (directives ++ others).foldl (Merged.add view) {}
  let named := Std.HashSet.ofList (others.map fun a => (view a).name)
  {m with chosen := m.chosen.map fun a => if named.contains (view a).name then own a else a}

/-- What two requests have in common if one of them says nothing new for GNU ld. -/
def Wish.key (r : Wish) : String × String × Nat := (r.name,r.target,r.ordinal.elim 0 (·+1))

/-- The order of GNU ld's list. -/
def Wish.upTo (p r : Wish) : Bool := decide (p.name < r.name) || p.name == r.name &&
  (decide (p.target < r.target) || p.target == r.target && decide (p.key.2.2 ≤ r.key.2.2))

/-- The first one for each key. -/
def firsts : List α → List α
  | [] => []
  | a :: rest => a :: (firsts rest).filter fun b => (view b).key != (view a).key

/-- The later of two requests for a name adds its number and its flags. -/
def Wish.joined (p r : Wish) : Wish := {p with ordinal := r.ordinal <|> p.ordinal, nameless := p.nameless || r.nameless}

/-- GNU ld looks at the objects last, forgets requests that it has already, whatever flags they have, sorts, and joins those for one name:
the first target, the last number and every flag. -/
def mergeGnu (join : α → Wish → α) (all : List α) : Merged α :=
  let (directives,others) := all.partition fun a => (view a).directive
  let sorted := (firsts view (others ++ directives)).mergeSort fun a b => (view a).upTo (view b)
  {chosen := (sorted.foldl (init := []) fun out a => match out with
    | b :: rest => if (view b).name == (view a).name then join b ((view b).joined (view a)) :: rest else a :: out
    | [] => [a]).reverse}

/-- A number that two requests give. Those of objects count once if they are the same. -/
def repeated (all : List α) : Option Nat :=
  let numbers := all.filterMap fun a => (view a).ordinal
  numbers.zipIdx.findSome? fun (n,i) => if (numbers.take i).contains n then some n else none

/-! ### `--kill-at` -/

/-- What `--kill-at` leaves of a name. LLD cuts at the first `@`, and GNU ld at the `last`. The `@` in front of a `__fastcall` function goes too, and
names of C++ stay whole. -/
def cut (last : Bool) (name : String) : String :=
  let all := name.toList
  if all.head? = some '?' then name else
    let bare := if all.head? = some '@' then all.tail else all
    let left := if last && bare.contains '@' then (bare.reverse.dropWhile (· != '@')).tail.reverse else bare.takeWhile (· != '@')
    if left.isEmpty then name else String.ofList left

/-- The first one for each name. -/
def firstNamed (all : List α) : List α :=
  (all.foldl (init := (([] : List α),(∅ : Std.HashSet String))) fun (out,seen) a =>
    if seen.contains (view a).name then (out,seen) else (a :: out,seen.insert (view a).name)).1.reverse

/-- `rename` cuts the name. If several get one name, the first counts, in the order of the names before. This is GNU ld's rule for all exports. LLD has
it for definitions that nobody named, except that its order is that of a hash table. It cuts the names of requests before it merges them. -/
def cutNamed (rename : α → α) (all : List α) : List α :=
  firstNamed view ((all.mergeSort fun a b => decide ((view a).name ≤ (view b).name)).map rename)

end PeLink.Link
