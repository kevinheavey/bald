import ArgsPeOptions

/-! `/dll` in a link that is not shared. -/
open Aeneas Aeneas.Std Result bald_args_pe_options
namespace PeDllCases

def DllShared := match (do
    let (_,mode) ← pe.select_dll none (.Lld ⟨false,true,false⟩)
    let r ← bald_args_output_mode.OutputMode.requests mode
    ok (r.shared,r.pie,r.relocatable)).match with
  | .ok r => some r
  | _ => none

end PeDllCases
