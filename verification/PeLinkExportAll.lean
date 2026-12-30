import PeLinkResolve
import PeLinkExports
import PeLinkReserved

/-! MinGW linkers export every definition of a DLL when nothing chooses
what to export. They leave out what the compiler's own libraries and startup
files define, and what importing makes. -/
namespace PeLink.Link
open CoreLink
open Std

/-- Every definition of the link that can be exported, by name. -/
def exportAll (m : Machine) (bfd : Bool) (excluded privates wholes : Array String) (r : Resolved) : Array Offered :=
  let reserved := Reserved.of m bfd
  let excluded := HashSet.ofList excluded.toList
  -- The name without the underscore of i386.
  let plain := fun (s : String) => if s.startsWith "_" then (s.drop 1).toString else s
  let shared := r.files.map fun
    | .object o => !o.path.startsWith "<" && !reserved.hides privates wholes o.path
    | .import _ => false
  let all := r.table.globals.toList.filterMap fun g => do
    let d ← g.chosen
    let .object o ← r.files[d.file]? | none
    let kind ← match d.claim with
      | .common _ => some ImportKind.data
      | .regular | .comdat .. =>
        match o.symbols[d.symbol]!.location with
        | .inside n => some (if o.sections[n]!.flags &&& 0x20000000 != 0 then .code else .data)
        | _ => none
      | _ => none
    let e : Offered := { name := if m == .i386 then plain g.name else g.name, symbol := g.name, link := g.name, kind }
    if shared[d.file]! && !reserved.has (if bfd then e.name else g.name) && !g.name.startsWith "__imp_" &&
        !excluded.contains e.name && (r.table.find? ("__imp_" ++ g.name)).isNone then
      some e
    else none
  (all.mergeSort fun a b => decide (a.name ≤ b.name)).toArray

end PeLink.Link
