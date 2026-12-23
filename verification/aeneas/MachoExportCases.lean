import MachoIncrExports

/-! Names in a small trie with the exports `a` at 1 and `ab` at 2, which is weak. -/
open Aeneas Aeneas.Std Result
namespace MachoExportCases

/-- The trie, where `flags` belong to the export `ab`. -/
def trie (flags : Std.U8) : List Std.U8 :=
  [0#u8,1#u8,97#u8,0#u8,5#u8,2#u8,0#u8,1#u8,1#u8,98#u8,0#u8,12#u8,2#u8,flags,2#u8,0#u8]

/-- The address of a name's export. The outer option is the trie's validity. -/
def find (flags : Std.U8) (sought : List Std.U8) (small : sought.length ≤ 4) : Option (Option Nat) :=
  match (bald_macho_incr_exports.lookup (.from (trie flags) (by simp [trie]; scalar_tac)) (.from sought (by scalar_tac))).match with
  | .ok o => o.map fun t => t.map (·.addr.val)
  | _ => none

/-- `ac`, which is not an export. -/
def MAC4 := find 4#u8 [97#u8,99#u8] (by simp)

/-- `ab` as a re-export, which Bald never writes. -/
def ExportWeak := find 12#u8 [97#u8,98#u8] (by simp)

end MachoExportCases
