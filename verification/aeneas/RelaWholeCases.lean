import ElfReplaceRela

/-! Two rows, of which the first is for a place that the patch lays out again. -/
open Aeneas Aeneas.Std Result bald_elf_replace_rela
namespace RelaWholeCases


/-- The offsets and symbols of the rows that stay. -/
def GoneRow : Option (List (Nat × Nat)) :=
  let row (at_ : Std.U64) (sym : Std.U32) : bald_elf_replace_elf.Rela := ⟨at_,sym,8#u32,0#i64⟩
  let gone : core.ops.function.Fn Unit bald_elf_replace_elf.Rela Bool :=
    ⟨⟨⟨fun _ r => ok (r.offset = 1#u64)⟩,fun _ r => ok (r.offset = 1#u64,())⟩,fun _ r => ok (r.offset = 1#u64)⟩
  match (whole gone (⟨fun _ v => ok (core.result.Result.Ok v)⟩ : core.ops.function.FnOnce Unit _ _) (⟨fun _ v => ok v⟩ : core.ops.function.FnOnce Unit _ _)
    (.from [row 1#u64 5#u32,row 2#u64 7#u32] (by simp; scalar_tac)) () () (.from [] (by simp)) () none).match with
  | .ok (core.result.Result.Ok rows) => some (rows.val.map fun r => (r.offset.val,r.sym.val))
  | _ => none

end RelaWholeCases
