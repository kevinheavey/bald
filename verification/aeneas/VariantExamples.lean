import VariantCases

open Aeneas Aeneas.Std Wasm.Offers

#guard run [] == some (false,0,0)
#guard run [call 7#u32 false] == some (true,0,1)
#guard run [indirect 3#u32 false,call 4#u32 true] == some (false,0,1)
#guard run [call 0#u32 true,call 1#u32 true,call 2#u32 false] == some (true,0,3)
#guard run [offer 1#u32 true,indirect 2#u32 false] == some (false,0,1)
#guard run (demandable ++ [offer 1#u32 true,offer 1#u32 true]) == some (false,1,2)
#guard run (demandable ++ [offer 0#u32 true]) == some (false,0,2)

-- More than a hundred saved classes. Promoting an existing slot leaves
-- the old head and all unrelated signatures available.
private def large := offer 0#u32 false :: (List.range 110).map fun i =>
  call (.ofNatCore ((i+1)%2^32) (Nat.mod_lt _ (by decide))) false

#guard run (large ++ [offer 67#u32 true]) == some (true,67,111)
#guard run (large ++ [offer 67#u32 true,offer 0#u32 false,offer 80#u32 true]) == some (true,80,111)
#guard run (large ++ [offer 67#u32 true,offer 67#u32 false]) == some (false,67,111)
