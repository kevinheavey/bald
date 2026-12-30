import PeSectionOrder

/-! Observations of the order of section names. -/
open Aeneas Aeneas.Std Result bald_pe_section_order
namespace PeNameCases

/-- `.CRT$XCA` or with one more letter: they share the first eight bytes. -/
def named (more : Bool) : Slice Std.U8 := .from ([46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,67#u8,65#u8] ++ if more then [65#u8] else []) (by split <;> simp <;> scalar_tac)

def both : core.ops.function.FnOnce Unit Unit (Slice Std.U8 × Slice Std.U8) := ⟨fun _ _ => ok (named false,named true)⟩

def NameOrder := match (do let a ← name_key (named false); let b ← name_key (named true); key_order both a b ()).match with
  | .ok o => some o
  | _ => none

private def byte (b : Std.U8) : Slice Std.U8 := .from [b] (by simp; scalar_tac)

/-- The key of the import `3` of the DLL `2` in the archive `1`. -/
def ImportKeyRole : Option (List Nat) := match (import_key.import_key (byte 1#u8) (byte 2#u8) 1#u8 (byte 3#u8)).match with
  | .ok k => some (k.val.map fun b => b.val)
  | _ => none
def ImportKeyDll := ImportKeyRole

end PeNameCases
