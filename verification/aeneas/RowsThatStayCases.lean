import ElfReplaceSymtabRows

/-! A definition without a name. The patch lays out again what is at its address, which is in section 7 then. Any other section is
the ninth now. -/
open Aeneas Aeneas.Std Result bald_elf_replace_symtab_rows
namespace RowsThatStayCases
set_option linter.unusedTactic false

instance : Foreign Unit := ⟨Unit⟩
/-- The address is laid out again, no name is a linker's, and no other constant is empty. -/
instance : Calls Unit := by
  constructor <;>
    first
    | exact fun (_ : Slice Std.U8) => ok false
    | exact fun (_ : Unit) (_ : Std.U64) => ok true
    | exact (ok (.from [95#u8] (by simp; scalar_tac)) : Result (Slice Std.U8))
    | exact fun _ => ok (.from [] (by simp))
    | exact fun _ _ => ok none

/-- The section of the row that stays, if the objects laid out again had these names. -/
private def kept (names : List (Slice Std.U8)) (home : Std.U32) : Option (Option Nat) :=
  let thread : core.ops.function.Fn Unit bald_elf_replace_elf.Symbol Bool := ⟨⟨⟨fun _ _ => ok true⟩,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩
  let place : core.ops.function.Fn Unit Std.U64 Std.U32 := ⟨⟨⟨fun _ _ => ok 7#u32⟩,fun _ _ => ok (7#u32,())⟩,fun _ _ => ok 7#u32⟩
  let number : core.ops.function.Fn Unit Std.U32 Std.U32 := ⟨⟨⟨fun _ _ => ok 9#u32⟩,fun _ _ => ok (9#u32,())⟩,fun _ _ => ok 9#u32⟩
  let none_ {α : Type} : Slice α := .from [] (by simp)
  let r : Rows (σ := Unit) Unit Unit Unit := ⟨none_,(),⟨names⟩,⟨[]⟩,⟨[]⟩,⟨[]⟩,⟨[]⟩,none_,none_,none,⟨[]⟩,none_,false,(),(),()⟩
  match (Rows.keep thread place number r ⟨0#u32,18#u8,0#u8,home,64#u64,8#u64⟩ true).match with
  | .ok (.Ok k) => some (k.map (·.shndx.val))
  | _ => none

def StaleRow := kept [] 1#u32
def ForgottenRow := kept [.from [] (by simp)] 1#u32
/-- An absolute one, which is at no address of the image. -/
def RenumberedRow := kept [] 65521#u32

end RowsThatStayCases
