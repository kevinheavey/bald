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

/-- One more request, in the order of `lld-link`. The first one for a name counts, except that a name in another DLL replaces a symbol, as
Microsoft's linker has it, and that the command line replaces what an object says of the same symbol. -/
private def Merged.add (m : Merged α) (a : α) : Merged α :=
  let r := view a
  match m.chosen.find? fun b => (view b).name == r.name with
  | none => {m with chosen := m.chosen ++ [a]}
  | some b =>
    let p := view b
    if p.target != r.target && !r.forward then {m with dropped := m.dropped ++ [r.target]}
    -- A request that says the same again changes nothing, not even who asked.
    else if r.forward && !p.forward || p.target == r.target && p.directive && !r.directive && {p with directive := false} != r then
      {m with chosen := m.chosen.map fun c => if (view c).name == r.name then a else c}
    else m

/-- LLD and Microsoft's linker look at the objects first. `own` says that a request is not only one of an object. -/
def mergeWindows (own : α → α) (all : List α) : Merged α :=
  let (directives,others) := all.partition fun a => (view a).directive
  let m := (directives ++ others).foldl (Merged.add view) {}
  let named := Std.HashSet.ofList (others.map fun a => (view a).name)
  {m with chosen := m.chosen.map fun a => if named.contains (view a).name then own a else a}

/-- GNU ld looks at the objects last, sorts, and joins all requests for a name: the first target, the last number and every flag. -/
def mergeGnu (join : α → Wish → α) (all : List α) : Merged α :=
  let (directives,others) := all.partition fun a => (view a).directive
  let key := fun (a : α) => let r := view a; (r.name,r.target,r.ordinal.elim 0 (·+1))
  let less := fun (x y : String × String × Nat) => x.1 < y.1 || x.1 == y.1 && (x.2.1 < y.2.1 || x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)
  let sorted := (others ++ directives).mergeSort fun a b => less (key a) (key b)
  {chosen := (sorted.foldl (init := []) fun out a => match out with
    | b :: rest => if (view b).name == (view a).name then
        let (p,r) := (view b,view a)
        join b {p with ordinal := r.ordinal <|> p.ordinal, nameless := p.nameless || r.nameless} :: rest else a :: out
    | [] => [a]).reverse}

/-- A number that two requests give. Those of objects count once if they are the same. -/
def repeated (all : List α) : Option Nat :=
  let numbers := all.filterMap fun a => (view a).ordinal
  numbers.zipIdx.findSome? fun (n,i) => if (numbers.take i).contains n then some n else none

/-- `rename` gives names that another export can have already. That one stays, and of several new ones the first. -/
def renamed (rename : α → α) (all : List α) : List α :=
  let name := fun (a : α) => (view a).name
  let kept := Std.HashSet.ofList ((all.filter fun a => name (rename a) == name a).map name)
  (all.foldl (init := (([] : List α),kept)) fun (out,seen) a =>
    let b := rename a
    if name b == name a then (b :: out,seen) else if seen.contains (name b) then (out,seen) else (b :: out,seen.insert (name b))).1.reverse

end PeLink.Link
