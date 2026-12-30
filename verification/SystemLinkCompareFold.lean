import SystemLinkScan
import LinkIdentical

/-! Which input sections may share one address after `--icf`. -/
namespace SystemLink.Compare
open Std

/-- What the command asks for. -/
structure Folding where
  /-- `--icf=all` instead of `safe`. -/
  all : Bool
  /-- Names after `--keep-unique`. -/
  keep : List String := []

/-- Nothing writes to the section after the loader is done. -/
def constant (d : Contribution) : Bool :=
  !d.zero && !d.tls && (!d.writes || d.name == ".data.rel.ro" || d.name.startsWith ".data.rel.ro.")

/-- The compiler's list of symbols with a significant address, if the object has a valid one. -/
def significant (file : ObjectFile) : Option (Array Nat) := do
  let d ← file.sections.find? (·.kind == 0x6fff4c03)
  guard (d.link != 0 && (file.sections[d.link]?).any (·.kind == 2) && d.data.size == d.size)
  LinkIdentical.indices d.data 0 d.size

/-- Sections, by file and index, whose address the program can compare. Those
are the symbols in the compiler's table, all of an object without one, and
what other modules can see. The user gives up on functions with `all`. -/
def Folding.unique (f : Folding) (p : Plan) : HashSet (Nat × Nat) := Id.run do
  let l := p.link
  let mut out := {}
  let place := fun (k : Key) => match l.place k with
    | .inside i n _ => some (i,n)
    | _ => none
  let ignored := fun (x : Nat × Nat) => f.all && l.source.files[x.1]!.sections[x.2]!.code
  for i in [:l.source.files.size] do
    let file := l.source.files[i]!
    let rows := (significant file).getD (Array.range file.symbols.size)
    for s in rows do
      if s < file.symbols.size then
        if let some x := place (l.key i s) then
          if !ignored x then out := out.insert x
  for k in exportable p.options l do
    if let some x := place k then
      if !ignored x then out := out.insert x
  for name in f.keep do
    if let some x := l.source.index[name]?.bind place then out := out.insert x
  return out

end SystemLink.Compare
