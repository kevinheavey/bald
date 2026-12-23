import PeLinkResolve
import CoreLinkLive

/-! The sections that reach the output. -/
namespace PeLink
open CoreLink
open Std

/-- Text for the linker, comments, and sections that an image leaves out. -/
def Section.dropped (s : Section) : Bool := s.flags &&& 0xa00 != 0

/-- IMAGE_SCN_MEM_DISCARDABLE, as debug information has. The program does not
need such a section, so it does not keep others. -/
def Section.discardable (s : Section) : Bool := s.flags &&& 0x2000000 != 0

/-- A section of an object in the link. -/
abbrev Piece := Nat × Nat

/-- The section that this one lives and dies with. GCC writes no symbol for
the `.pdata$F` of a function `F` in a group, so there the name tells. -/
def Section.parent (s : Section) (leaders : HashMap String Nat) : Option Nat :=
  match s.comdat with
  | some ⟨.associative n,_,_,_⟩ => some n
  | some ⟨_,some _,_,_⟩ => none
  | _ =>
    if s.flags &&& 0x1000 == 0 then none else
      match s.name.splitOn "$" with
      | first::rest => if [".pdata",".xdata",".eh_frame"].contains first then leaders["$".intercalate rest]? else none
      | [] => none

/-- The names that lead groups, with their sections. A weak function `F` of
Clang leads its group as `.weak.F.default.G`, but the code is still in `.text$F`. -/
def ObjectFile.leaders (o : ObjectFile) : HashMap String Nat :=
  -- The names of sections lack the underscore of i386 symbols.
  let plain := fun (s : String) => if o.machine == some .i386 && s.startsWith "_" then (s.drop 1).toString else s
  let led := (List.range o.sections.size).filterMap fun n =>
    ((o.sections[n]!.comdat).bind (·.leader)).map fun k => (n,o.sections[n]!,plain o.symbols[k]!.name)
  let code := led.filterMap fun (n,s,_) =>
    if s.flags &&& 0x20000000 == 0 then none else some ("$".intercalate ((s.name.splitOn "$").drop 1),n)
  HashMap.ofList (code ++ led.map fun (n,_,name) => (name,n))

/-- The sections in input order. With `collect`, a COMDAT section stays
only if something needs it, as for `/opt:ref`. Any other section is a
root, unless it goes with a parent. `extra` chooses the discardable sections
to keep. -/
def Resolved.live (r : Resolved) (collect : Bool) (extra : Section → Bool := fun _ => false) : Array (Piece × Section) := Id.run do
  let mut pieces : Array Piece := #[]
  let mut bases := #[]
  let mut leaders := #[]
  for loaded in r.files, f in [0:r.files.size] do
    bases := bases.push pieces.size
    leaders := leaders.push (match loaded with
      | .object o => o.leaders
      | .import _ => {})
    if let .object o := loaded then
      for n in [:o.sections.size] do pieces := pieces.push (f,n)
  let get := fun (p : Piece) => match r.files[p.1]! with
    | .object o => some (o,o.sections[p.2]!)
    | .import _ => none
  let at_ := fun (d : Nat × Nat) => match r.files[d.1]! with
    | .object o => match o.symbols[d.2]!.location with
      | .inside n => some (bases[d.1]!+n)
      | _ => none
    | .import _ => none
  let mut start := r.roots.filterMap fun name => (r.named name).bind at_
  let mut children : HashMap Nat (List Nat) := {}
  for x in [:pieces.size] do
    let (f,n) := pieces[x]!
    let some (o,s) := get (f,n) | continue
    match s.parent leaders[f]! with
    | some parent => children := children.insert (bases[f]!+parent) (x :: children.getD (bases[f]!+parent) [])
    | none =>
      if (s.flags &&& 0x1000 == 0 || !collect) && !r.discarded f o n then start := x :: start
  let next := fun x =>
    match get pieces[x]! with
    | none => []
    | some (_,s) =>
      let f := pieces[x]!.1
      children.getD x [] ++ if s.dropped || s.discardable then [] else s.fixups.toList.filterMap fun q =>
        (r.definition f q.target).bind at_
  let live := (Live.needed pieces.size next start).toArray
  return pieces.zip live |>.filterMap fun (p,live) => do
    let (o,s) ← get p
    if live && !s.dropped && (!s.discardable || extra s) && !r.discarded p.1 o p.2 then some (p,s) else none

end PeLink
