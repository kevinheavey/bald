module
public import PatchPolicy.Types
@[expose] public section

/-! The two iterator loops are supplied separately. The extracted
dispatcher calls them with the actual arguments of each branch. -/
open Aeneas Aeneas.Std
namespace PatchPolicy
open bald_input_patch_spans bald_input_fingerprint

abbrev Region := Option (Std.U64 × Std.U64)
abbrev Removed := Option (alloc.vec.Vec (Std.U32 × Std.U32))
abbrev Buffer := Slice Std.U8

class Scans where
  matchesOutput : union.WindowView → SecFp → Buffer → Region → Removed → Buffer → Result Bool
  changedGaps : union.WindowView → SecFp → Buffer → Region → Buffer →
    Result (Option (alloc.vec.Vec GapCopy))

set_option linter.concreteInstances false

def bald_input_patch_compare.matches_output [s : Scans] := s.matchesOutput
def bald_input_patch_compare.changed_gaps [s : Scans] := s.changedGaps

end PatchPolicy
