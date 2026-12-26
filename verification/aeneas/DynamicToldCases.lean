import ElfReplaceImageDynamic

/-! A table with one entry, its tag 5 and its value 6, and a patch that gives it the value 9. -/
open Aeneas Aeneas.Std Result bald_elf_replace_image_dynamic
namespace DynamicToldCases

/-- Where the new value goes, and its first byte. The entry is at 16. -/
def ToldPlace : Option (List (Nat × Nat)) :=
  let get : core.ops.function.Fn Unit Std.U64 (Option (Std.U64 × Std.U64)) :=
    let look (tag : Std.U64) := if tag = 5#u64 then some (16#u64,6#u64) else none
    ⟨⟨⟨fun _ tag => ok (look tag)⟩,fun _ tag => ok (look tag,())⟩,fun _ tag => ok (look tag)⟩
  match (bald_elf_replace_image_dynamic.tell get () ⟨.new _,.new _⟩ (.from [(5#i64,some 9#u64),(7#i64,none)] (by simp; scalar_tac))).match with
  | .ok (some _,w) => some (w.bytes.val.map fun w => (w.1.val,(w.2.val.map (·.val)).headD 0))
  | _ => none

end DynamicToldCases
