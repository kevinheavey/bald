import ElfReplaceSymtab

/-! A weak function of 5 bytes, 2 bytes into a section at 0x100, and an old row that only goes if it is global. -/
open Aeneas Aeneas.Std Result bald_elf_replace_symtab
namespace DefinitionRowsCases

def names : core.ops.function.FnOnce Unit Unit (Slice Std.U8) := ⟨fun _ _ => ok (.from [120#u8] (by simp; scalar_tac))⟩
def pins : core.ops.function.FnOnce (Option Std.U64) (Slice Std.U8) (Option Std.U64) := ⟨fun p _ => ok p⟩
def sections : core.ops.function.Fn Unit Std.U64 Std.U32 where
  FnMutInst := { FnOnceInst := ⟨fun _ _ => ok 7#u32⟩, call_mut := fun _ _ => ok (7#u32,()) }
  call _ _ := ok 7#u32
def thread : core.ops.function.FnOnce Unit Std.U64 (core.result.Result (Std.U64 × Std.U32) Str) := ⟨fun _ _ => ok (.Ok (0#u64,0#u32))⟩

/-- The address and size of both rows, if there are any. -/
def published (owner : Option Std.U64) : List Nat :=
  match (do
    let d ← definition.locate names pins ⟨0#u32,34#u8,0#u8,1#u32,2#u64,5#u64⟩ (.from [none,some 256#u64] (by simp; scalar_tac))
      (.from [false,true] (by simp; scalar_tac)) () owner
    match d with
    | .Ok (some d) => do
      let r ← definition.Definition.rows sections thread d 9#u32 9#u64 () ()
      match r with
      | .Ok (a,b) => ok [a.value.val,a.size.val,b.value.val,b.size.val]
      | .Err _ => ok []
    | _ => ok [] : Result (List Nat)).match with
  | .ok l => l
  | _ => []

/-- Another object supplies the name. -/
def RowLoser := published none
/-- The function has moved away from 0x80. -/
def RowMoved := published (some 128#u64)

/-- Whether a share keeps an old local row. -/
def RowKept : Option Bool :=
  let row : bald_elf_replace_elf.Symbol := ⟨1#u32,2#u8,0#u8,1#u32,0#u64,8#u64⟩
  let answer (global : Bool) : core.result.Result (Option bald_elf_replace_elf.Symbol) String := .Ok (if global then none else some row)
  let keep : core.ops.function.Fn Unit (bald_elf_replace_elf.Symbol × Bool)
      (core.result.Result (Option bald_elf_replace_elf.Symbol) String) :=
    ⟨⟨⟨fun _ a => ok (answer a.2)⟩,fun _ a => ok (answer a.2,())⟩,fun _ a => ok (answer a.2)⟩
  match (retained.retained.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6SymbolOptionResultSymbolString.call_mut
      keep ((),false) row).match with
  | .ok (kept,_) => some kept.isSome
  | _ => none

end DefinitionRowsCases
