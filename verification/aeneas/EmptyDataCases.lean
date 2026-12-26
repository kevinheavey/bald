import LayoutUserPlacement

/-! Where the empty data segment goes behind three ends of read-only data, as in GNU ld 2.42. -/
open Aeneas Aeneas.Std Result bald_layout_user_placement
namespace EmptyDataCases

private def place (x : Std.U64) (flags : Std.U32) : Option Nat :=
  match ((⟨.X86_64,.Normal,.Loadable,4096#u64,4096#u64,false⟩ : empty_data.Cursor).empty x flags).match with
  | .ok v => some v.val
  | _ => none

def EmptyPlace : List (Option Nat) := [place 0x402008#u64 4#u32,place 0x403001#u64 4#u32,place 0x403001#u64 5#u32]

end EmptyDataCases
