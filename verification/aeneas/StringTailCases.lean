import StringTail

/-! The names `b`, `ab` and `c` in a table of eight bytes that starts with two zeros. -/
open Aeneas Aeneas.Std Result bald_string_tail
namespace StringTailCases

def word (l : List Std.U8) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice Std.U8 := .from l h

def sorted : Sorted where
  names := .from [word [98#u8], word [97#u8, 98#u8], word [99#u8]] (by simp; scalar_tac)
  keys := .from [(0#u64, 2#u32), (0#u64, 1#u32), (0#u64, 0#u32)] (by simp; scalar_tac)

def place (offsets : Std.Usize → Std.U64 → Bool) : Option (List (Option Std.U8)) :=
  match (Sorted.place sorted ⟨0#usize, 3#usize⟩ 2#usize (.from (List.replicate 5 none) (by simp; scalar_tac)) offsets).match with
  | .ok (room, _) => some room.val
  | _ => none

/-- How much the names add, the bytes, and the only offset with which `place` returns for each name. -/
def table : Option Nat × Option (List Nat) × List (Option Nat) :=
  ((match (Sorted.size sorted ⟨0#usize, 3#usize⟩).match with | .ok n => some n.val | _ => none),
    (place fun _ _ => true).map fun room => room.map fun x => (x.map (·.val)).getD 256,
    (List.range 3).map fun id => (List.range 16).find? fun q => (place fun slot x => slot.val != id || x.val == q).isSome)

def TailOffset := table
def TailNul := table
def TailOwner := table
def TailSize := table

end StringTailCases
