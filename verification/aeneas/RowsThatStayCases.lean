import ElfReplaceSymtabRows

/-! A definition without a name, in section 1. The patch lays out again what is at its address, which is in section 7 then. -/
open Aeneas Aeneas.Std Result bald_elf_replace_symtab_rows
namespace RowsThatStayCases

instance : Foreign Unit := by constructor <;> exact Unit
instance : Calls Unit where
  function0 _ _ _ := fail .undef
  function1 _ _ _ _ := fail .undef
  function2 _ _ _ _ := fail .undef
  function3 _ := ok (.from [] (by simp))
  function4 _ _ _ _ := fail .undef
  function5 := ok (.from [95#u8] (by simp; scalar_tac))
  function6 := ok (.from [64#u8] (by simp; scalar_tac))
  function7 _ _ := ok none
  function8 _ _ := ok true
  function9 _ := ok false
  function10 _ := fail .undef
  function11 _ _ := fail .undef
  function12 _ := fail .undef

/-- The section of the row that stays, if the objects laid out again had these names. -/
private def kept (names : List (Slice Std.U8)) : Option (Option Nat) :=
  let thread : core.ops.function.Fn Unit bald_elf_replace_elf.Symbol Bool := ⟨⟨⟨fun _ _ => ok true⟩,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩
  let place : core.ops.function.Fn Unit Std.U64 Std.U32 := ⟨⟨⟨fun _ _ => ok 7#u32⟩,fun _ _ => ok (7#u32,())⟩,fun _ _ => ok 7#u32⟩
  let none_ {α : Type} : Slice α := .from [] (by simp)
  let r : Rows (σ := Unit) Unit Unit := ⟨none_,(),⟨names⟩,⟨[]⟩,⟨[]⟩,⟨[]⟩,⟨[]⟩,none_,none_,none,none_,none_,false,(),()⟩
  match (Rows.keep thread place r ⟨0#u32,18#u8,0#u8,1#u32,64#u64,8#u64⟩ true).match with
  | .ok (.Ok k) => some (k.map (·.shndx.val))
  | _ => none

def StaleRow := kept []
def ForgottenRow := kept [.from [] (by simp)]

end RowsThatStayCases
