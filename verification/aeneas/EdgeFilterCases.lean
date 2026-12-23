import GcSectionScan

/-! Edges 0 and 34 share a place in the table. -/
open Aeneas Aeneas.Std Result bald_gc_section_scan
namespace EdgeFilterCases

private def run : List Std.U32 → EdgeFilter → Result (List Bool)
  | [],_ => ok []
  | e :: es,f => do
    let (new,f) ← EdgeFilter.insert f e
    let rest ← run es f
    ok (new :: rest)

/-- Whether the filter passes on each edge. -/
def CollidingEdges : Option (List Bool) :=
  match (EdgeFilter.new 6#usize >>= run [0#u32,0#u32,1#u32,34#u32,0#u32]).match with
  | .ok out => some out
  | _ => none

end EdgeFilterCases
