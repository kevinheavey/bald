import Reloc

/-! The flags of optional names that no input defines, and words that take the answer of a resolver. -/
open Aeneas Aeneas.Std Result bald_reloc
namespace LoaderWordsCases

private def optional (visibility : Std.U8) : bald_resolve_types.Global :=
  ⟨Slice.from [] (by simp),0#u32,.WeakUndef,0#u8,0#u8,visibility,0#u8,.None,false,false,0#u8⟩

/-- The loader looks for the first name. The second is hidden, so it stays undefined. -/
def WeakFlags : List (Option Nat) := [0#u8,2#u8].map fun visibility =>
  match (undefined_weak_flags (optional visibility) ⟨33#u8,true,false⟩ false).match with
  | .ok f => some f.val
  | _ => none

/-- Without an addend, a word gets the answer. With one it gets the address of the stub. -/
def Answers : List (Option Bool) := [(0#i64,true),(8#i64,false)].map fun word =>
  match (takes_answer .X86_64 none 0#u32 word).match with
  | .ok b => some b
  | _ => none

end LoaderWordsCases
