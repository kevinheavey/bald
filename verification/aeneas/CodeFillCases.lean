import ElfCodeFill

/-! Padding of a gap of thirteen bytes, which takes two no-ops. -/
open Aeneas Aeneas.Std Result bald_elf_code_fill
namespace CodeFillCases

private def fill (n : Nat) (h : n ≤ Std.Usize.max) : Option (List Nat) :=
  match (code_fill_for .X86_64 false (.from (List.replicate n 0xcc#u8) (by simpa using h)) 0#u64).match with
  | .ok s => some (s.val.map (·.val))
  | _ => none

/-- The prefix of the long no-op. -/
def FillLong : Option (List Nat) := (fill 13 (by scalar_tac)).map (·.take 3)

/-- The last three bytes hold one shorter no-op. -/
def FillShort : Option (List Nat) := (fill 13 (by scalar_tac)).map (·.drop 10)

end CodeFillCases
