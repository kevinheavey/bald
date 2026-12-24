import InputCachePatch

/-! The verdict about a section of ten bytes that was recorded with eight. It has no room to grow, so there is none. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch
namespace PlanVerdictCases

def verdict : Option (Option Nat) :=
  match (inspect ⟨fun _ _ => ok .Changed⟩ ⟨fun _ _ => ok none⟩ { check := .Hashed, flags := 2#u8, size := 8#u32, sechash := 1#u64, winhash := 1#u64 }
    { sechash := 2#u64, winhash := 1#u64, eligible := true, pad := true, executable := true, body := ⟨0#usize,10#usize⟩, rela := none,
      alloc := true, relocated := false, check := .Hashed } () ()).match with
  | .ok (some .Skip) => some (some 0)
  | .ok (some (.Defer _)) => some (some 1)
  | .ok (some (.Restore _)) => some (some 2)
  | .ok (some .Resize) => some (some 3)
  | .ok none => some none
  | _ => none

def PlanRoom := verdict

end PlanVerdictCases
