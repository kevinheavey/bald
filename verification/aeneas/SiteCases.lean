import LayoutDynInputs
import SiteExample

/-! What each of the three steps leaves of the five words of `SiteExample`, by their numbers. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_inputs SiteExample
namespace SiteCases

private def shown (r : Result (core.result.Result Unit Unit × alloc.vec.Vec bald_input_types.SectionRelocationId)) : Option (List Nat) := match r.match with
  | .ok (.Ok (),l) => some (l.val.map (·.relocation.val))
  | _ => none

/-- The local symbol of a dropped section goes. -/
def SiteLocals : Option (List Nat) := shown (eligibility.retain_local_targets file places 0#u32 folded sites)
/-- The name in an excluded section goes. The rest stays in order. -/
def SiteKept : Option (List Nat) := shown (bald_reloc_recovery.excluded.retain files (.from [places] (by simp; scalar_tac)) 0#u32 names true sites)
/-- The name in an excluded section goes. -/
def SiteExcluded : Option (List Nat) := shown (bald_reloc_recovery.excluded.retain files (.from [places] (by simp; scalar_tac)) 0#u32 names true sites)
/-- The two thread-local variables go. -/
def SiteThreads : Option (List Nat) := shown (do
  let l ← bald_reloc_recovery.tls.retain files names flags 0#usize sites
  ok (.Ok (),l))
/-- Words in a section without contents go. -/
def SiteSilent : Option (List Nat) := shown (do
  let (r,left) ← bald_layout_dyn_scan_noload.filter_sites noted none (.from [hollow] (by simp; scalar_tac)) names (flags,.from [] (by simp)) 0#u32 (.X86_64,false)
  ok (r,left.absolute_sites))
end SiteCases
