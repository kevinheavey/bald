import DriverOptionsTrie

/-! One lookup in a table where `-a` takes a joined value and `-ab` is a complete name. -/
open Aeneas Aeneas.Std Result bald_driver_options_trie
namespace TrieCases

abbrev Node := Std.U16 × Std.U16 × Std.U8 × Std.U8 × Std.U8 × Std.U8

def blank : Node := (0#u16,0#u16,0#u8,0#u8,0#u8,0#u8)

def table : Slice Node := .from (((List.replicate 99 blank).set 45 (1#u16,0#u16,0#u8,0#u8,0#u8,0#u8)
  |>.set 97 (46#u16,0#u16,0#u8,1#u8,0#u8,0#u8)).set 98 (98#u16,0#u16,1#u8,0#u8,0#u8,0#u8))
  (by simp only [List.length_set,List.length_replicate]; scalar_tac)

/-- The complete name wins, so the short alias is withdrawn. -/
def DRV2 : Option (Nat × Nat) :=
  match (lookup table (toStr "-ab") false).match with
  | .ok (matched,short) => some (matched.val,short.val)
  | _ => none

end TrieCases
