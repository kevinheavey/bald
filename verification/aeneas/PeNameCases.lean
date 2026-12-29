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

end PeNameCases
