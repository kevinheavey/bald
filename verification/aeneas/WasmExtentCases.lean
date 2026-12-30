import WasmOutputKind

/-! The end of a table, that of one that is too long for 32 bits, and the limit of one that may not grow. -/
open Aeneas Aeneas.Std Result bald_wasm_output_kind
namespace WasmExtentCases

def last (base entries : Std.U64) : Option Nat :=
  match (table.Extent.new base entries false).match with
  | .ok (.Ok e) => some e.end.val
  | _ => none

def ExtentEnd := last 5#u64 2#u64
def ExtentLong := last 4294967295#u64 1#u64
def ExtentMost : Option Nat :=
  match (table.Policy.maximum (.Defined false false) 3#u64).match with
  | .ok (some n) => some n.val
  | _ => none

end WasmExtentCases
