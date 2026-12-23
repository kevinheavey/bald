import PeIncrSelection

/-! One image is empty. -/
open Aeneas Aeneas.Std Result bald_pe_incr_selection
namespace ImageSameCases

def SameLength : Option Bool :=
  match (same .alone (Array.to_slice (Array.repeat 1#usize 0#u8)) (Array.to_slice (Array.repeat 0#usize 0#u8))).match with
  | .ok out => some out
  | _ => none

end ImageSameCases
