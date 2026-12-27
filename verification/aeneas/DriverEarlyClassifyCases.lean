import ElfFinishResolution

/-! Stop both foreign calls with an error. A successful observation thus
depends on taking the serial exit, including for an empty slice. -/
open Aeneas Aeneas.Std Result bald_elf_finish_resolution
open bald_layout_bin_classify bald_performance_policy
namespace DriverEarlyClassifyCases

local instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
  Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

local instance : Calls Unit where
  function0 _ _ _ := ok (.Err ())
  function1 _ _ _ _ := ok (.Err ())

def EarlyClassifySkip : Bool :=
  match (classify_all .alone () (.from [] (by simp)) (.from [] (by simp))
      .Keep (none,none) () false).match with
  | .ok (.Ok none) => true
  | _ => false

def EarlyClassifyCutoff : Option Bool :=
  match (merge.PRODUCTION >>= fun p => p.parallel_bin 8192#usize).match with
  | .ok x => some x
  | _ => none

end DriverEarlyClassifyCases
