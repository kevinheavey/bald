import LayoutScriptInputOrder

/-! Priorities as GCC and Clang write them, and names without one. -/
open Aeneas Aeneas.Std Result bald_layout_script_input_order
namespace InitPrioritiesCases

def read (s : String) : Option Nat :=
  let bytes : List Std.U8 := s.toUTF8.toList.map fun b => ⟨BitVec.ofNat 8 b.toNat⟩
  if h : bytes.length ≤ Usize.max then
    match (init_priority_of (.from bytes h)).match with
    | .ok r => r.map UScalar.val
    | _ => none
  else none

def InitDigits := [read ".init_array.00101",read ".init_array.101",read ".init_array.1a",read ".init_array."]
def InitLegacy := [read ".ctors.65434",read ".dtors.00001",read ".init_array.7"]
end InitPrioritiesCases
