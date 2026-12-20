import ReuseFaults

open Aeneas Aeneas.Std Wasm.Reuse

#guard sequence [] == some ([],[])
#guard sequence [(30#u64,0#u64),(30#u64,1#u64),(31#u64,1#u64)] ==
  some ([true,false,true],[(30,31),(31,32)])
#guard sequence [(5#u64,2#u64),(4#u64,4#u64),(1#u64,4#u64),(6#u64,3#u64)] ==
  some ([true,false,true,false],[(1,5),(5,7)])
#guard sequence [(18446744073709551614#u64,0#u64),(18446744073709551614#u64,2#u64)] ==
  some ([true,false],[(18446744073709551614,18446744073709551615)])
#guard probe 0#u8 0#u8 0#u8 0 == some true
#guard probe 1#u8 0#u8 0#u8 0 == some false
#guard probe 1#u8 0#u8 0#u8 20 == some false
#guard probe 1#u8 0#u8 5#u8 21 == some true
#guard probe 1#u8 14#u8 0#u8 21 == some true
#guard probe 1#u8 27#u8 2#u8 21 == some true
#guard probe 1#u8 28#u8 0#u8 21 == some false
#guard probe 2#u8 2#u8 6#u8 21 == some false
