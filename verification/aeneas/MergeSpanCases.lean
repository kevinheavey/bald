import ValidateMerge

/-! A shorter previous section, whole and with a corrupt last byte. -/
open Aeneas Aeneas.Std Result bald_validate_merge
namespace MergeSpanCases

def bytes (a b : Std.U8) : Slice Std.U8 := (Array.make 2#usize [a,b]).to_slice
def live : Slice Std.U8 := (Array.make 3#usize [1#u8,2#u8,3#u8]).to_slice

def span (r : Result prior.Span) : Option (Option Nat) := match r.match with
  | .ok .CheckLive => some none
  | .ok (.Inactive n) => some (some n.val)
  | _ => none

def MergeEqual := span (prior.classify (bytes 7#u8 8#u8) (bytes 7#u8 9#u8) (bytes 7#u8 8#u8))
def MergeWhole := span (prior.classify (bytes 7#u8 8#u8) live (bytes 7#u8 9#u8))

end MergeSpanCases
