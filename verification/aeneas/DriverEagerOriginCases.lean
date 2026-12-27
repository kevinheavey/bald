import InputOrigin

open Aeneas Aeneas.Std Result bald_input_origin
namespace DriverEagerOriginCases

private def old : Origin := ⟨2147483653#u32,7#u32,2147483649#u32⟩

def EagerMixedRank : Option Nat :=
  match (old.with_rank 1024#u32).match with
  | .ok o => some o.rank.val
  | _ => none

def EagerLostNative : Option Nat :=
  match (old.with_archive_name_len 9#u32).match with
  | .ok o => some o.archive_name_len.val
  | _ => none

end DriverEagerOriginCases
