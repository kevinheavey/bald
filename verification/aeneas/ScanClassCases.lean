import RelocScanX8664Classes

/-! The classes of a direct field, a call, a TLS access and a size. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64_classes
namespace ScanClassCases

def ScanClass := match (build_rclass false false false false false).match with
  | .ok t => some ([2,4,19,32].map fun i : Nat => (t.val[i]?).map fun c : Std.U8 => c.val)
  | _ => none

/-- The class of a 32-bit word in an executable, a PIE and a shared library -/
def ScanTable := [(false,false),(true,false),(false,true)].map fun (pie,shared) =>
  match (do let t ← link_classes false (Array.make 5#usize [pie,shared,false,false,false]); Array.index_usize t 10#usize).match with
  | .ok c => some c.val
  | _ => none
/-- The class of a 64-bit word in a shared library -/
def ScanWord := match (build_rclass false true false false false).match with
  | .ok t => (t.val[1]?).map fun c : Std.U8 => c.val
  | _ => none

end ScanClassCases
