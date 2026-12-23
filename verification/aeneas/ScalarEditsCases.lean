import ElfIncrRoute

/-! Edits of a PC32 record and its neighbour, observed as numbers. -/
open Aeneas Aeneas.Std Result bald_elf_incr_route
namespace ScalarEditsCases

/-- A record at offset zero with this type, symbol and addend byte. -/
def record (kind symbol addend : Std.U8) : List Std.U8 :=
  List.replicate 8 0#u8 ++ [kind,0#u8,0#u8,0#u8,symbol,0#u8,0#u8,0#u8,addend] ++ List.replicate 7 0#u8

def table (a b : List Std.U8) (h : (a ++ b).length ≤ 64) : Slice Std.U8 := .from (a ++ b) (by scalar_tac)

/-- Each edit as its number, mask and words. -/
def seen (old new : Slice Std.U8) : Option (List (Nat × Nat × List Nat)) :=
  match (scalar_changes .X86_64 old new).match with
  | .ok (some cs) => some (cs.val.map fun c => (c.ordinal.val,c.mask.val,c.words.val.map (·.val)))
  | _ => none

/-- Only the second record differs, in its symbol and addend. -/
def EditMask : Bool := seen (table (record 2#u8 0#u8 0#u8) (record 2#u8 3#u8 4#u8) (by decide)) (table (record 2#u8 0#u8 0#u8) (record 2#u8 5#u8 6#u8) (by decide)) ==
  some [(1,6,[2,5,6,0])]

/-- A PC32 field may become PLT32. -/
def EditPlt : Bool := seen (table (record 2#u8 0#u8 0#u8) [] (by decide)) (table (record 4#u8 0#u8 0#u8) [] (by decide)) == some [(0,1,[4,0,0,0])]

/-- A 64-bit field may not become a 32-bit one. -/
def EditWidth : Bool := seen (table (record 1#u8 0#u8 0#u8) [] (by decide)) (table (record 10#u8 0#u8 0#u8) [] (by decide)) == none

/-- A record of another field is no edit. -/
def EditPlace : Bool := seen (table (record 2#u8 0#u8 0#u8) [] (by decide)) (table (1#u8 :: (record 2#u8 1#u8 0#u8).tail) [] (by decide)) == none

end ScalarEditsCases
