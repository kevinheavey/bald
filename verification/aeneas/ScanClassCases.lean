import RelocScanX8664Classes

/-! The classes of a direct field, a call, a TLS access and a size. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64_classes
namespace ScanClassCases

def ScanClass := match (build_rclass false false false false false).match with
  | .ok t => some ([2,4,19,32].map fun i : Nat => (t.val[i]?).map fun c : Std.U8 => c.val)
  | _ => none

/-- The classes of a PC-relative field with and without symbols to look at -/
def ScanTable := [false,true].map fun symbols =>
  match (Link.classes ⟨false,false,false,symbols,false,false⟩).match with
  | .ok t => (t.val[2]?).map fun c : Std.U8 => c.val
  | _ => none

end ScanClassCases
