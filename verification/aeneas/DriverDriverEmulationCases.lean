import ArgsTypes

open Aeneas Aeneas.Std Result bald_args_types.bald_args_pe_gnu
namespace DriverDriverEmulationCases

-- The empty line cannot enter any option table.
local instance : bald_args_types.Foreign Unit where
  function0 := fun _ _ => fail .panic
  function1 := fun _ => fail .panic
  function2 := fun _ _ => fail .panic
  function3 := fun _ _ => fail .panic

def BfdEmulationDefault : Option Bool :=
  match (emulation .Gnu (some (Slice.val (toStr "ld.bfd"))) (Slice.new _) false none).match with
  | .ok .Other => some false
  | .ok .Pe => some true
  | _ => none

end DriverDriverEmulationCases
