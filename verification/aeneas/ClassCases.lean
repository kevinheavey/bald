import BumpallocClasses

/-! One size per edit: the last step class member and the first
power-of-two bucket. -/
open Aeneas Aeneas.Std Result bald_bumpalloc_classes
namespace ClassCases

def value (r : Result Std.Usize) : Option Nat :=
  match r.match with
  | .ok x => some x.val
  | _ => none

def DRV6 := value (class_of 16#usize)
def BucketPower := value (bucket_size 129#usize)

end ClassCases
