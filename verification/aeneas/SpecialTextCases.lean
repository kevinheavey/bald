import LayoutScriptFlags

/-! `.data`, and `.text` twice. The first `.text` is the special one. -/
open Aeneas Aeneas.Std Result bald_layout_script_flags
namespace SpecialTextCases

private def titled (n : List Std.U8) (few : n.length ≤ 5) : bald_layout_merge_types.OutputSection :=
  { «name» := .from n (by scalar_tac), flags := 6#u64, sh_type := 1#u32, script_command := none, align := 1#u64, size := 1#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64
    rank := 0#u16, mbind_node := 0#u16, inputs := 1#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }
private def text := titled [46#u8,116#u8,101#u8,120#u8,116#u8] (by decide)

def SpecialText : Option Nat :=
  match (special_text (.from [titled [46#u8,100#u8,97#u8,116#u8,97#u8] (by decide),text,text] (by simp; scalar_tac))).match with
  | .ok (some id) => some (UScalar.val (ty := .U32) id)
  | _ => none
end SpecialTextCases
