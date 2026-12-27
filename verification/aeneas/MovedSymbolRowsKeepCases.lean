import MovedSymbolRowsKeep
import MovedSymbolRowsCases

/-! Exercise the translated filter on the same move as MovedSymbolRowsCases.
The span model queries the unmerged ranges. The two names in the string
table are each one byte long, so each terminating zero is at offset one. -/
open Aeneas Aeneas.Std Result bald_elf_replace_symtab_rows
open MovedSymbolRows RowsThatStay
namespace MovedSymbolRowsKeepCases

inductive Model where | test

local instance : Foreign Model := ⟨List (Nat × Nat)⟩
local instance : Calls Model where
  function0 := fun _ => ok (.from [] (by simp))
  function1 := ok (.from [95#u8] (by simp; scalar_tac))
  function2 := ok (.from [95#u8] (by simp; scalar_tac))
  function3 := fun _ _ => ok (some 1#usize)
  function4 := fun rs a => ok (rs.any fun r => decide (r.1 ≤ a.val ∧ a.val < r.1 + r.2))
  function5 := fun _ => ok false

def thread : core.ops.function.Fn Unit bald_elf_replace_elf.Symbol Bool :=
  ⟨⟨⟨fun _ _ => ok true⟩,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩
def place : core.ops.function.Fn Unit Std.U64 Std.U32 :=
  ⟨⟨⟨fun _ _ => ok 7#u32⟩,fun _ _ => ok (7#u32,())⟩,fun _ _ => ok 7#u32⟩
def number : core.ops.function.Fn Unit Std.U32 Std.U32 :=
  ⟨⟨⟨fun _ _ => ok 9#u32⟩,fun _ _ => ok (9#u32,())⟩,fun _ _ => ok 9#u32⟩
def x : Text := .from [120#u8] (by simp; scalar_tac)
def y : Text := .from [121#u8] (by simp; scalar_tac)
def objects : List (Old Text) :=
  [⟨true,[⟨72,8,true⟩],[(y,72)]⟩,⟨false,[⟨64,8,false⟩],[(x,68)]⟩]
def rows : Rows (σ := Model) Unit Unit Unit :=
  let none_ {α : Type} : Slice α := .from [] (by simp)
  ⟨.from [120#u8,0#u8,121#u8,0#u8] (by simp; scalar_tac), replaced false objects,
    ⟨globals objects⟩,⟨[]⟩,⟨[]⟩,⟨[]⟩,⟨[]⟩,none_,none_,none,⟨[]⟩,none_,false,(),(),()⟩

theorem concrete : Inputs objects rows := by
  refine ⟨fun a => ?_,fun _ => Iff.rfl⟩
  change ok ((replaced false objects).any fun r => decide (r.1 ≤ a.val ∧ a.val < r.1 + r.2)) = ok true ↔ _
  simp [Covers,List.any_eq_true]

def run (i : Std.U32) (a : Std.U64) : Option (Option Nat) :=
  match (Rows.keep thread place number rows ⟨i,17#u8,0#u8,1#u32,a,4#u64⟩ true).match with
  | .ok (.Ok k) => some (k.map (·.shndx.val))
  | _ => none

#guard run 0#u32 68#u64 == some none
#guard run 2#u32 72#u64 == some (some 9)
#print axioms concrete
end MovedSymbolRowsKeepCases
