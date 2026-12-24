import Reloc

/-! The flags of optional names that no input defines. -/
open Aeneas Aeneas.Std Result bald_reloc
namespace LoaderWordsCases

private def optional (visibility : Std.U8) : bald_resolve_types.Global :=
  ⟨Slice.from [] (by simp),0#u32,.WeakUndef,0#u8,0#u8,visibility,0#u8,.None,false,false,0#u8⟩

/-- The loader looks for the first name. The second is hidden, so it stays undefined. -/
def WeakFlags : List (Option Nat) := [0#u8,2#u8].map fun visibility =>
  match (undefined_weak_flags (optional visibility) ⟨1#u8,true,false,false⟩ false).match with
  | .ok f => some f.val
  | _ => none

end LoaderWordsCases
